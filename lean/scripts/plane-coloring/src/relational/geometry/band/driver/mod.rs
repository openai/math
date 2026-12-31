use super::*;
use crate::band_claims::{Demand, Pack};
use std::path::Path;

pub(super) type Stamp = usize;
pub(super) const RANK_W: usize = 24;

/// Used by the forward scheduler to allocate globally fresh intervals of
/// stamps (proof ranks). For parallel independent steps: clone the clock
/// BEFORE starting each; merge by maximum.
#[derive(Clone, Copy, Debug, Ord, PartialOrd, Eq, PartialEq)]
pub(super) struct Clock {
    pub next: Stamp,
}
impl Default for Clock {
    fn default() -> Self {
        Clock { next: 1 }
    } // reserves 0 for static axioms
}
impl Clock {
    pub fn tick(&mut self) -> Stamp {
        self.reserve(1)
    }
    pub fn reserve(&mut self, n: usize) -> Stamp {
        let x = self.next;
        self.next += n;
        assert!(crate::relational_algebra::bits(self.next) <= RANK_W);
        x
    }
    pub fn merge(&mut self, other: Clock) {
        *self = (*self).max(other);
    }
}

#[macro_use]
mod dump;
pub(super) use dump::Dump;

pub(super) trait BandComponent {
    /// Load solver artifacts, or a stub for an absent module.
    fn load(dir: &Path) -> Self
    where
        Self: Sized;

    fn dictionary(&self, _k: &BandData, _args: &mut crate::relational_rules::Args) {}

    fn register<'a>(
        &'a self,
        _k: &'a BandData,
        _i: &'a crate::relational_rules::Instance,
        _r: &mut Register<'a>,
    ) {
    }
}

impl BandComponent for () {
    fn load(_: &Path) {}
}

pub(super) struct Register<'a> {
    pack: Pack<'a>,
    pub goals: Vec<String>,
    obligations: std::collections::BTreeMap<
        String,
        Box<dyn Fn(&crate::relational_rules::Obligation) -> crate::relational_algebra::Thm + 'a>,
    >,
}
impl<'a> Register<'a> {
    pub fn pack(&mut self) -> &mut Pack<'a> {
        &mut self.pack
    }
    pub fn new(pack: Pack<'a>) -> Self {
        Register { pack, goals: vec![], obligations: Default::default() }
    }

    /// Override proof builder for a registry obligation (exact hyps).
    pub fn obligation(
        &mut self,
        name: &str,
        f: impl Fn(&crate::relational_rules::Obligation) -> crate::relational_algebra::Thm + 'a,
    ) {
        assert!(self.obligations.insert(name.into(), Box::new(f)).is_none());
    }

    pub fn finish(&mut self) {
        self.pack.seal();
    }
}

impl<'a> std::ops::Deref for Register<'a> {
    type Target = Pack<'a>;
    fn deref(&self) -> &Self::Target {
        &self.pack
    }
}
impl std::ops::DerefMut for Register<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.pack
    }
}

/// BandComponent field; may be explicitly omitted when testing a subset of modules.
macro_rules! band_data {
    ($($k:ident $file:ty)*) => {
        pub(super) struct BandData {

            $(pub $k: $file,)*
        }
        impl BandData {
            pub fn load(dir: &Path) -> Self {
                Self {  $($k: <$file as BandComponent>::load(dir),)* }
            }
            fn components(&self) -> Vec<&dyn BandComponent> {
                vec![$(&self.$k,)*]
            }
        }
    };
}

band_data! {
    node NodeData
    edge EdgeData
    sq SquareData
    tube TubeData
    air AirData
    pay PayoffData
    ang AngularData
}

impl BandData {
    pub fn instantiate(
        &self,
        spec: &crate::relational_rules::Spec,
    ) -> crate::relational_rules::Instance {
        let mut args = crate::relational_rules::Args::default();
        for rec in self.components() {
            rec.dictionary(self, &mut args);
        }
        spec.instantiate(&args)
    }

    pub fn register<'a>(
        &'a self,
        i: &'a crate::relational_rules::Instance,
        prev: Option<&'a Demand>,
    ) -> Register<'a> {
        let mut r = Register::new(Pack::new(i.schema.clone(), RANK_W, prev));
        for rec in self.components() {
            rec.register(self, i, &mut r);
        }
        r.finish();
        r
    }
}

mod generate;
pub(super) fn driver_main(args: &[String]) {
    generate::run(args)
}
