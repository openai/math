module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.API
public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.FRep.HT
public import OAI.ArithmeticGeometry.Langlands.ZpMatRep

/-!
# Interface for eg arithmetic interpolation of global matrices

See `API` for the chart condition. Uniformity in choices of embedding is
natural since they differ by conjugations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

open ArithmeticGeometry.Langlands

/-- Interpolation interface. -/
class GlobalLift [PeriodRings] : Prop where
  interpolate {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : ZpMatRep p (AbsGal ℚ) ι) (hg : M.barRep.Geometric) (he : M.barRep.Effective) :
    ∃ w : ℕ, 1 ≤ w ∧ ∃ c : ℕ, 4 ≤ c ∧
      ∀ i : ClosureHom ℚ ℚ_[p], MatrixCanLift (fun g : inertia p => M (i.galMap g)) w c

end OAI.NumberTheory.Langlands.WeightMonodromy.Lift
