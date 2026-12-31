//! For leaf proofs: decode concrete literals.
use super::*;

impl Data {
    pub fn square(self) -> Tm {
        self.fields[16]
    }
    pub fn concrete(self, i: I) -> Tm {
        self.wild(i).not()
    }
}

#[derive(Clone, Copy)]
pub struct Decode {
    pub d: Data,
    pub l: Labels,
    pub b: Tm,
}

impl Labels {
    pub fn decode(self, d: Data) -> Decode {
        Decode { d, l: self, b: self.book.row(d.square()) }
    }

    /// As in Cert::actual, truncate first.
    pub fn actual(self, key: Tm) -> Assignment {
        self.assign(key.resize(PAYLOAD))
    }
}

impl Decode {
    pub fn zone(self) -> Tm {
        self.l.za.value(self.b, self.d.fields[0])
    }
    pub fn port(self, u: I) -> Tm {
        self.l.port(self.b, idx(u), self.d.fields[11 + u])
    }
    pub fn pipe(self, u: I) -> Tm {
        self.l.pipe(self.b, self.d.fields[0], idx(u), self.d.fields[1 + u])
    }
    pub fn test(self) -> Tm {
        self.l.test(self.b, self.d.fields[15])
    }
    pub fn xzone(self) -> Tm {
        self.l.za.value(self.b, self.d.fields[6])
    }
    pub fn xpipe(self, u: I) -> Tm {
        self.l.pipe(self.b, self.d.fields[6], idx(u), self.d.fields[7 + u])
    }
}

impl Assignment {
    /// Given a concrete literal hit, fire the corresponding decoding.
    /// For pipe, typically call also on zone; needed to justify
    /// using Decode::pipe with zone from row.
    pub fn reveal(self, p: &mut Proof, d: Data, i: I) {
        assert!(p.knows(d.concrete(i)));
        let c = match i {
            0 => self.y.z,
            1..=4 => self.y.qs[i - 1],
            6 => self.x.z,
            7..=10 => self.x.qs[i - 7],
            11..=14 => self.ports[i - 11],
            15 => self.test,
            _ => panic!("not encoded"),
        };
        assert!(p.equal(c.safe(), d.fields[i]));
        if !p.knows(c.check) {
            p.goal(c.check, |_| {});
        }
    }
}

impl Data {
    /// Given mask hit and pivot i, learn that bit.
    pub fn learn_bit(self, p: &mut Proof, actual: &resolution::Fields<Tm>, i: I) {
        let x = actual[i];
        let bit = resolution::bit(self.mask, x);
        assert!(p.knows(self.mask_hit(actual)));
        assert!(p.knows(self.pivot_is(i)));
        p.goal(bit, |p| {
            assert!(p.knows(self.full()));
            p.mask_zero(128, x);
            p.mask_not(Tm::zero(128), x);
        });
    }
}
