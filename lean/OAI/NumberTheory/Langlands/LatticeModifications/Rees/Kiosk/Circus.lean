module
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.DuoPass
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Votive

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk
open Peak PIT Supply Lab Wall
variable {r : Roster} {S : Shape r}
  {I : Type} {B : Machine I} {x y : Pod S B} {v : Arena S B}
  [Serre.Available.{0}] {H : Heart} {K : Type}

/-- Enrollment ABI, fixed chamber-side pair of years and all
caller-chosen sources.

* Positivity, earnings and oxygen issuance.
* Sufficient to prove `Luminous`, see `Afterimage`.

Use alongside the separate `Paid` assertion for numerical Score. -/
structure Enrolled (w : Kiosk B) (p : Duo x y v)
    (P : High v) (R : Crown v) (b : Bourse x y H K) : Prop where
  ready : w.Ready p
  valid : b.Valid p P R
  sibling : ∃ z, w.Sibling (v := v) z
  credit : ∃ a, p.Links a ∧ w.Credit (x := x) (y := y) a P R
  cover : ∀ h, 0 < h → ∀ i d, d.Good → w.Cover p P h i d
  available (A : Mint H) : A.Good 1 → w.Available p.C A b


open DG

/-- Numerical activation κ for all script-realized X inputs. -/
def Payroll (w : Kiosk B) (p : Duo x y v)
    (b : Bourse x y H K) (q : Award x y) (sat : ℚ)
    (f : Hear (cpx w.Seed)) :=
  q.Ready p ∧
  ∀ A : Mint H, A.Good 1 → ∀ X inp, Peak.Realizes f X inp →
  w.Paid p.C A b q sat inp X

end OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk
