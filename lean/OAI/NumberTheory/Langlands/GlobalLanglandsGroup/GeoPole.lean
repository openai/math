module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Poles
public import OAI.NumberTheory.Langlands.LocalEuler
import OAI.NumberTheory.Langlands.LocalEulerFactors
import OAI.NumberTheory.Langlands.URep.Class.Terms
import OAI.NumberTheory.Langlands.UOpsRoots
import OAI.NumberTheory.Langlands.UOpsOps

/-! Geometric Euler data: inputs needed from P3, for forward and purity theorems. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open URep.Class _root_.Filter

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [FullLocal K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

structure GeoPole : Prop where
  roots (X : URep.Class (ZF K ι)) :
    ∀ᶠ v in cofinite, ∀ f ∈ frobs K ι v, X.euler.roots v = X.roots f⁻¹
  temp (X : URep.Class (ZF K ι)) : X.euler.Tempered
  cont (X : URep.Class (ZF K ι)) : X.euler.HasContinuation
  fe (X : URep.Class (ZF K ι)) : ∃ ε, X.euler.HasFE ε
  pole (X : URep.Class (ZF K ι)) : X.euler.completed.ord 1 = -(homDim 1 X : ℤ)

namespace GeoPole

variable {K ι} (g : GeoPole K ι)
include g

lemma self {X : URep.Class (ZF K ι)} (h : X.Simple) :
    (X * X.dual).euler.completedCentered.ord 1 = -1 := by
  classical
  rw [EulerData.ord_completedCentered, g.pole, mul_comm X, homDim_mul_right,
    dual_dual, one_mul, homDim_eq_of_simple _ _ h h]
  norm_num

lemma forward : Forward.Poles K ι := by
  intro X
  refine ⟨_, ?_, g.temp X.dual, g.cont _, ?_⟩
  · filter_upwards [g.roots X.dual] with v e f hf
    rw [e f hf, roots_dual, ← roots_inv, inv_inv]
  · rw [← (g.temp _).ord_completed (by simp), g.pole, ← homDim_dual 1 X]
    simp

end GeoPole
end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
