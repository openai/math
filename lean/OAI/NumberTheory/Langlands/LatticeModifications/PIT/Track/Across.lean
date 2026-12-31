module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Track.Reading

/-!
Specification for invariance of marked assays
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace Track

open Supply Cube Tariff

variable {I : Type} {M : Machine I}

structure Inv (s : Station I) {p : Lamps M}
    (x : Qty) (T : I → Tokens) (P : Plate p) (X : I → Tokens) : Prop where
  ok : ∃ y, Plus s T y X ∧ s.F.White (x+y) ∧ Squeeze s (x+y) (x+y) P P

/-- The assays give equivalent answers after horizontal switch.
This is only about probes on both sides *at the same width*, possibly
a negative width. Probe spelling here allows the given edges themselves
to be active, as we can switch apart from them.
-/
structure Across (s : Station I) (p : Lamps M)
    (x : Qty) (T A B : I → Tokens) (m n : I → Marker) : Prop where
  edge {E : Battery M} {X : I → Tokens} {P Q : Plate p} (f : Op X E)
    {r t v w} :
    RankOne M s.U E →
    Inv s x T P (fun _ => ∅) → Inv s x T Q X →
    Auth s A r → Auth s (addenda A X) t →
    Auth s B v → Auth s (addenda B X) w →
    Reach s P Q f A (addenda A X) m r t →
    Reach s P Q f B (addenda B X) n v w
  layer {l : ℕ} {E : Battery M} {Y : Fin l → I → Tokens} {P Q : Vtx l → Plate p}
    (f : ∀ j, Op (Y j) E) {r t} (need : Vtx l → Prop) (k : ℕ) :
    RankOne M s.U E → patches s Y →
    (∀ v, need v → Inv s x T (P v) (fill Y v)) →
    (∀ v, need v → Inv s x T (Q v) (fill Y v)) →
    (∀ v, k ≤ level v + 1 → level v ≤ k + 1 → need v) →
    Receives s need A Y r → Receives s need B Y t →
    Read s P Q f A m r k → Read s P Q f B n t k

def Swaps (s : Station I) (p : Lamps M) :=
  ∀ {x T A B m n}, Allowed s.U s.K s.F T → s.Open T →
    Steppe s x T A m → Steppe s x T B n → Across s p x T A B m n

end Track

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
