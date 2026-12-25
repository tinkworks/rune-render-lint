//! What one rule may take: some time, and some memory on top of what the tree takes. A rule asks as it works
//! ([`Budget::tick`]), and one that is over is unwound to where it began ([`Budget::run`]), so that what it held is
//! given back and the next rule runs.

use std::cell::Cell;
use std::fmt;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::str::FromStr;
use std::time::{Duration, Instant};

use cap::Cap;

/// Counts the bytes that are allocated, and limits nothing: an allocation that is refused would end the whole run.
#[global_allocator]
static ALLOCATED: Cap<std::alloc::System> = Cap::new(std::alloc::System, usize::MAX);

/// A length of time as it is written on the command line: `500ms`, `30s`, `5m`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Time(Duration);

/// A number of bytes as it is written on the command line: `500KB`, `200MB`, `2GB`, in powers of 1000.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Bytes(usize);

const TIMES: &[(&str, u64)] = &[("m", 60_000), ("s", 1000), ("ms", 1)];
const SIZES: &[(&str, u64)] = &[("GB", 1_000_000_000), ("MB", 1_000_000), ("KB", 1000)];

/// `30s` in the smallest of `units`. Zero is no budget: nothing could be checked in it.
fn parse(written: &str, units: &[(&str, u64)]) -> Result<u64, String> {
    let (number, unit) = written.split_at(written.find(|c: char| !c.is_ascii_digit()).unwrap_or(written.len()));
    let names = || units.iter().map(|(name, _)| *name).collect::<Vec<_>>().join(", ");
    let Some((_, size)) = units.iter().find(|(name, _)| *name == unit.trim()) else {
        return Err(format!("a whole number and one of {}", names()));
    };
    let number: u64 = number.parse().map_err(|_| format!("a whole number and one of {}", names()))?;
    number.checked_mul(*size).filter(|&n| n > 0).ok_or_else(|| "more than 0, and no more than can be counted".to_string())
}

/// `n` in the largest of `units` that gives a whole number.
fn show(n: u64, units: &[(&str, u64)], f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match units.iter().find(|(_, size)| n.is_multiple_of(*size)) {
        Some((name, size)) => write!(f, "{} {name}", n / size),
        None => write!(f, "{n} bytes"),
    }
}

impl FromStr for Time {
    type Err = String;

    fn from_str(written: &str) -> Result<Time, String> {
        parse(written, TIMES).map(|ms| Time(Duration::from_millis(ms)))
    }
}

impl fmt::Display for Time {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // Minutes would make `90s` and `120s` look unlike each other.
        show(u64::try_from(self.0.as_millis()).unwrap_or(u64::MAX), &TIMES[1..], f)
    }
}

impl FromStr for Bytes {
    type Err = String;

    fn from_str(written: &str) -> Result<Bytes, String> {
        let bytes = parse(written, SIZES)?;
        usize::try_from(bytes).map(Bytes).map_err(|_| "no more than can be counted".to_string())
    }
}

impl fmt::Display for Bytes {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        show(self.0 as u64, SIZES, f)
    }
}

/// What each rule may take.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Limits {
    pub(crate) time: Time,
    pub(crate) memory: Bytes,
}

/// Why a rule didn't come to its end.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Stopped {
    Time(Time),
    Memory(Bytes),
    /// A bug in the rule. What the others found still holds.
    Panicked,
}

impl fmt::Display for Stopped {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Stopped::Time(time) => write!(f, "over its budget after {time}"),
            Stopped::Memory(memory) => write!(f, "over its budget: it took more than {memory} of memory"),
            Stopped::Panicked => f.write_str("it panicked, which is a bug in rune-render-lint"),
        }
    }
}

/// What a rule that is at work may take, from when it began.
#[derive(Clone, Copy, Debug)]
struct Running {
    limits: Limits,
    began: Instant,
    /// The bytes that were allocated before it.
    before: usize,
}

/// The budget of the rule that is at work, if one is.
#[derive(Debug, Default)]
pub(crate) struct Budget(Cell<Option<Running>>);

impl Budget {
    /// Runs `rule` with `limits`. What it did before it was stopped is only what it changed itself.
    pub(crate) fn run<T>(&self, limits: Limits, rule: impl FnOnce() -> T) -> Result<T, Stopped> {
        self.0.set(Some(Running { limits, began: Instant::now(), before: ALLOCATED.allocated() }));
        let done = catch_unwind(AssertUnwindSafe(rule));
        self.0.set(None);
        done.map_err(|why| why.downcast::<Stopped>().map_or(Stopped::Panicked, |stopped| *stopped))
    }

    /// Ends the rule at work when it is over its budget. To be called wherever a rule's work can grow with the tree.
    pub(crate) fn tick(&self) {
        let Some(Running { limits, began, before }) = self.0.get() else { return };
        let stopped = if ALLOCATED.allocated().saturating_sub(before) > limits.memory.0 {
            Stopped::Memory(limits.memory)
        } else if began.elapsed() > limits.time.0 {
            Stopped::Time(limits.time)
        } else {
            return;
        };
        // Not a panic: it prints nothing.
        resume_unwind(Box::new(stopped));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn limits(time: &str, memory: &str) -> Limits {
        Limits { time: time.parse().expect("a time"), memory: memory.parse().expect("a size") }
    }

    #[test]
    fn a_budget_is_read_and_shown() {
        for (written, shown) in [("30s", "30 s"), ("5m", "300 s"), ("500ms", "500 ms"), ("1500 ms", "1500 ms"), ("2000ms", "2 s")] {
            assert_eq!(written.parse::<Time>().map(|t| t.to_string()), Ok(shown.to_string()));
        }
        for (written, shown) in [("2GB", "2 GB"), ("1500MB", "1500 MB"), ("1000KB", "1 MB")] {
            assert_eq!(written.parse::<Bytes>().map(|b| b.to_string()), Ok(shown.to_string()));
        }
        for wrong in ["", "30", "s", "0s", "-1s", "1.5s", "1h", "99999999999999999999s", "18446744073709551615m"] {
            assert!(wrong.parse::<Time>().is_err(), "{wrong}");
        }
        for wrong in ["2", "GB", "0GB", "2gb", "18446744073709551615GB"] {
            assert!(wrong.parse::<Bytes>().is_err(), "{wrong}");
        }
    }

    #[test]
    fn a_rule_that_never_ends_is_stopped() {
        let budget = Budget::default();
        let endless = budget.run(limits("5ms", "2GB"), || -> () {
            loop {
                budget.tick();
            }
        });
        assert_eq!(endless, Err(Stopped::Time(Time(Duration::from_millis(5)))));
        // The next has a budget of its own, and outside a rule there is none.
        assert_eq!(budget.run(limits("5m", "2GB"), || budget.tick()), Ok(()));
        budget.tick();
    }

    #[test]
    fn a_rule_that_takes_too_much_memory_is_stopped_and_gives_it_back() {
        let budget = Budget::default();
        let before = ALLOCATED.allocated();
        let hungry = budget.run(limits("5m", "50MB"), || -> () {
            let mut held = Vec::new();
            loop {
                held.push(vec![0_u8; 1_000_000]);
                budget.tick();
            }
        });
        assert_eq!(hungry, Err(Stopped::Memory(Bytes(50_000_000))));
        assert!(ALLOCATED.allocated() < before + 25_000_000);
    }

    #[test]
    fn a_rule_that_panics_is_not_taken_for_done() {
        assert_eq!(Budget::default().run(limits("5m", "2GB"), || -> () { panic!("a bug") }), Err(Stopped::Panicked));
    }
}
