module

public import OAI.ArithmeticGeometry.Langlands.ZpMatRep
public import OAI.NumberTheory.Langlands.FRep.GeoGlobal
public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.API

/-!
# Representation input to winding

Uses the exact conclusion of P7 interpolation API; also continuity
and finite ramification (for the winding cost theorem).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticGeometry.Langlands

open WeightMonodromy.Lift

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Continuity, finite ramification, and interpolation after each
choice of embedding at the coefficient prime. -/
structure Interpolable (M : ZpMatRep p (AbsGal ℚ) ι) : Prop where
  continuous : M.barRep.IsContinuous
  finitelyRamified : M.barRep.FinitelyRamified
  lift : ∃ w : ℕ, 1 ≤ w ∧ ∃ c : ℕ, 4 ≤ c ∧
    ∀ i : ClosureHom ℚ ℚ_[p], MatrixCanLift (fun g : inertia p => M (i.galMap g)) w c

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
