module

public import OAI.NumberTheory.Langlands.Reconstruct

/-!
# Variant for cross-prime rank bounds and reconstruction prerequisites
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open WeilDegree Jordan

/-- Comparison from one-sided simultaneous rank and nullity inequalities,
given dimension equality of the whole pairs. -/
class RankReconstruction : Prop where
  compare {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]
      {k l : Type} [Field k] [CharZero k] [IsAlgClosed k]
      [Field l] [CharZero l] [IsAlgClosed l]
      {ι : AlgClosure ℚ →+* k} {ι' : AlgClosure ℚ →+* l}
      {X : WD k W} {Y : WD l W} {w : ℝ} :
    X.Pure w → Y.Pure w → X.r.dim = Y.r.dim →
    (∀ g : W, 0 < deg g → ∀ x b,
      nullity (Y.coinv.ρ g) (ι' x) b ≤ nullity (X.coinv.ρ g) (ι x) b ∧
      Y.coinv.dim - nullity (Y.coinv.ρ g) (ι' x) b ≤
        X.coinv.dim - nullity (X.coinv.ρ g) (ι x) b) →
    SameWD ι ι' X Y

/-- Input bundle used alongside `WD.PureTheory`. -/
class Rebuild.PureFacts : Prop where
  iso {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]
      {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
      {X Y : WD k W} {w : ℝ} :
    X.Iso Y → Y.Pure w → X.Pure w
  norm {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]
      {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
      {X : WD k W} {w : ℝ} (hx : X.Pure w)
      (i : ℕ) {g : W} {x : k} :
    x ∈ (X.top i).roots g → HasAllNorm x ((q W : ℝ) ^ ((w - i) / 2 * deg g))

end OAI.NumberTheory.Langlands.WeightMonodromy
