module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.Panel

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open Arith Arith.Local
open Nat (Primes)

class Raise : Prop where
  raise {p q : Primes} {ρ : Res p} {P : Panel} {s : ℤ}
    (ne : q ≠ p) (h : ρ.Good) (t : P.Tame p) (sph : P q = .sph)
    (fires : P.Fires ρ) (hs : s^2 = 1)
    (ht : ρ.tr (FrobQ q) = (q.val + 1 : ZMod p) * s) :
    (P.set q (.st s)).Fires ρ

end OAI.NumberTheory.Transcendence.Modularity
