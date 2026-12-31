module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.AngleAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.VigilSight

/-!
# Backlit teller: Annual input for scalar defect estimates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open PIT Teller Emission Supply Wall

variable [Serre.Available.{0}]
    {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R : Roster} {S : Wall.Shape R} {F : Face} {Q : Counter S F}
    {x : Years K T} {U : UFrame I} {m : T.Records}

namespace Teller.Deposit

structure Backlight {p : x.Wide} (D : Deposit (m.station U F) (x.wide p m) Q)
    (n : ℕ) (δ : ℝ) : Prop where
  fits : ∃ b j, D.Fits b j ∧ F.light j = n
  sight : (x.wide p m).Sight U
  visible : (D.sun D.price.depth).Visible (x.wide p m) U δ
  nonneg : 0 ≤ δ

end Teller.Deposit

namespace Emission.Years

/-- A passbook issued by a backlit teller. -/
def Backlit (x : Years K T) (U : UFrame I) (m : T.Records)
    (Q : Counter S F)
    (n : ℕ) (δ : ℝ) (P : (x.scene U F m).Passbook Q.dir) :=
  ∃ (p : x.Wide) (D : Deposit (m.station U F) (x.wide p m) Q),
    D.Backlight n δ ∧ P = D.passbook

end Emission.Years
end OAI.NumberTheory.Langlands.LatticeModifications
