module

public import OAI.NumberTheory.Langlands.LatticeModifications.Backlit
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Sheaf
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reserve
public import OAI.NumberTheory.Langlands.LatticeModifications.Till.Vested

/-! # Budget ABI for backlit tellers -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter

open Teller Supply PIT Emission

variable {R : Roster} {S : Shape R} {F : Face}

/-- All backlit rows meeting the stockpile also meet the budget. -/
def Vestium (Q : Counter S F) (n j : ℕ) (r : ℚ) (b k : ℝ) : Prop :=
  ∀ [Serre.Available.{0}]
    {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {m : T.Records}
    {P : (x.scene U F m).Passbook Q.dir} {δ},
    x.Backlit U m Q n δ P →
    Reserve (m.station U F) (x.machine m) r b →
    ∀ y, x.sheaf U F m j y → P.till.Vested (P.seed.obj y) k δ

class PayAPI : Prop where
  pay {R : Roster} {S : Shape R} {F : Face} {Q : Counter S F} :
    Q.Healthy → ∀ n j,
      ∃ r : ℚ, 0 ≤ r ∧ ∀ b, 0 ≤ b → ∃ k, Q.Vestium n j r b k

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter
