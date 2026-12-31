module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Badge
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Petal
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Rotated velocities span
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

open Set Filter Topology Module LieAlg
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable [IsCompactLie G] {J : Wheel G V}

lemma yaw_one : yaw J 1 = J :=
  LinearMap.ext (fun x => congrArg J (Ad_one x))

variable [LieAlgebra.IsSimple ℝ (LieAlg G)]

lemma badge_span (n : J ≠ 0) : Submodule.span ℝ (range (Badge.tip (J:=J))) = ⊤ := by
  let U := Submodule.span ℝ (range (Badge.tip (J:=J)))
  have tip (t : Badge J) : t.tip ∈ U := Submodule.subset_span (mem_range_self t)
  have rot (a : G) (t : Badge J) :
      Ad a t.tip = (Badge.mk (t.g*a⁻¹) t.u t.w : Badge J).tip := by
    apply ext_inner_left ℝ
    intro x
    have k : ⟪x,Ad a t.tip⟫ = ⟪Ad a⁻¹ x,t.tip⟫ := by
      rw [← inner_Ad_Ad a⁻¹ x, ← Ad_mul, inv_mul_cancel, Ad_one]
    rw [k,Badge.tip,Badge.tip,aim_inner,aim_inner]
    change ⟪t.u,J (Ad t.g _) t.w⟫ = ⟪t.u,J (Ad (t.g*a⁻¹) x) t.w⟫
    rw [Ad_mul]
  have maps (a : G) : U ≤ U.comap (Ad a).toLinearEquiv.toLinearMap :=
    Submodule.span_le.mpr (by
      rintro _ ⟨t,rfl⟩
      change Ad a _ ∈ U
      rw [rot]; exact tip _)
  have st : Stable U := by
    intro x y hy
    refine U.closed_of_finiteDimensional.mem_of_tendsto
      (hasDerivAt_Ad_exp x y).tendsto_slope ?_
    filter_upwards with r
    rw [slope_def_module]
    exact U.smul_mem _ (U.sub_mem (maps _ hy) (maps _ hy))
  refine st.simple.resolve_left (fun e => n ?_)
  refine LinearMap.ext (fun x => ContinuousLinearMap.ext (fun v =>
    ext_inner_left ℝ (fun u => ?_)))
  have z := tip ⟨1,u,v⟩
  rw [e,Badge.tip, Badge.wheel] at z
  change aim (yaw J 1) u v = 0 at z
  rw [yaw_one] at z
  rw [← aim_inner,z]
  simp

lemma badge_induction (n : J ≠ 0) (P : LieAlg G → Prop)
    (tip : ∀ t : Badge J, P t.tip) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (smul : ∀ (r : ℝ) x, P x → P (r • x))
    (x) : P x := by
  let W : Submodule ℝ (LieAlg G) := {
    carrier := {y | P y}
    zero_mem' := zero
    add_mem' := add _ _
    smul_mem' := fun r x => smul r x }
  have h : ⊤ ≤ W := by
    rw [← badge_span n]
    exact Submodule.span_le.mpr (by rintro _ ⟨t,rfl⟩; exact tip t)
  exact h (show x ∈ _ from trivial)

lemma badge_ext (n : J ≠ 0) {L M : LieAlg G →ₗ[ℝ] LieAlg G}
    (k : ∀ t : Badge J, L t.tip = M t.tip) : L = M := by
  refine LinearMap.ext (badge_induction n _ k (by simp) ?_ ?_)
  · intro x y a b; rw [map_add,map_add,a,b]
  · intro r x a; rw [map_smul,map_smul,a]

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
