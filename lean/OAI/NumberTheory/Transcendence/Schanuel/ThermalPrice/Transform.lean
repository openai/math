module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Profile

/-!
## Transforming tensors for a fee
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}

def cost (v : Profile) (c : LocalIndex K) (t : ℝ) [Fintype X] [Nonempty X]
    (L : Layout Plane X) (x : X → K) : ℝ :=
  cold v L x * obs c x ^ t

lemma cost_nn (v : Profile) (c : LocalIndex K) (t : ℝ) [Fintype X] [Nonempty X]
    (L : Layout Plane X) (x : X → K) : 0 ≤ cost v c t L x :=
  mul_nonneg (cold_nn ..) (Real.rpow_nonneg (obs_nn ..) _)

lemma cost_ground [NumberField K] (v : Profile) (c : LocalIndex K) (t : ℝ) :
    cost v c t ground 1 = 1 := by simp [cost, obs_unit]

/-- One randomized transformation, exact on the specified input -/
inductive Transform (v : Profile) (c : LocalIndex K) (t : ℝ) [Fintype Y] [Fintype X]
    (L : Layout Plane Y) (y : Y → K) (N : Layout Plane X) (x : X → K) : ℝ → Prop
  | random {I : Type} [Fintype I] [Nonempty I] (M : I → Matrix X Y K) {a b : ℝ}
      (cold : ∀ i, cold v (N.prod L) (vec (M i)) ≤ a) (cool : MeanBound c M b)
      (exact : ∀ i, M i *ᵥ y = x) : Transform v c t L y N x (a * b ^ t)

namespace Transform

variable {v : Profile} {c : LocalIndex K} {t w : ℝ}

variable [Fintype Y] [Fintype X] {y : Y → K} {x : X → K} {d : ℝ}

lemma sure (M : Matrix X Y K) {a b : ℝ} (h : cold v (LX.prod LY) (vec M) ≤ a)
    (hb : Safe c M b) (he : M *ᵥ y = x) :
    Transform v c t LY y LX x (a * b ^ t) := .random _ (fun _ => h) hb.cool (fun _ => he)

variable [Nonempty Y] [Nonempty X]

lemma free (M : Matrix X Y K) {b : ℝ} (h : (LX.prod LY).Pure (vec M))
    (hb : Safe c M b) (he : M *ᵥ y = x) :
    Transform v c t LY y LX x (b ^ t) := by
  rw [← one_mul (b ^ t)]
  exact .sure M (cold_pure v h) hb he

lemma upper (v : Profile) (c : LocalIndex K) (t : ℝ) (L : Layout Plane X) (x : X → K) :
    Transform v c t ground 1 L x (cost v c t L x) := by
  refine .sure _ (cold_pull v (Layout.local_fst _ _) (fun _ => rfl)) (.col c x) ?_
  ext
  simp [Matrix.mulVec, dotProduct]

lemma nn (D : Transform v c t LY y LX x d) : 0 ≤ d := by
  obtain ⟨M,h,hb,_⟩ := D
  exact mul_nonneg ((cold_nn ..).trans (h (Classical.arbitrary _)))
    (Real.rpow_nonneg hb.1 _)

lemma pull [NumberField K] {f : X → Y} (h : LX.Local LY f)
    (hf : Function.Injective f) (he : ∀ i, x i = y (f i)) :
    Transform v c t LY y LX x 1 := by
  suffices Transform v c t LY y LX x (1 ^ t) by simpa
  refine .free _ (policy_pure h) (.policy c hf) ?_
  rw [policy_apply]
  exact (funext he).symm

open scoped Matrix.Norms.L2Operator in
lemma all (hy : y ≠ 0) : ∃ d, Transform v c t LY y LX x d := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
  let M := Matrix.of fun j k => if k = i then x j / y i else 0
  have : ∃ b, Safe c M b := by
    cases c with
    | some σ => exact ⟨_, Op.norm (M.map σ)⟩
    | none =>
      exact ⟨_, obs_nn none (vec M), fun j k => dy_le_obs (vec M) (j,k)⟩
  obtain ⟨b,hb⟩ := this
  refine ⟨_, .sure M le_rfl hb ?_⟩
  ext
  simp [Matrix.mulVec, dotProduct, M, div_mul_cancel₀ _ hi]

lemma right [Fintype Z] [Nonempty Z] (D : Transform v c t LY y LX x d)
    (L : Layout Plane Z) (z : Z → K) :
    Transform v c t (LY.prod L) (tmul y z) (LX.prod L) (tmul x z) d := by
  obtain ⟨M,h,hb,e⟩ := D
  refine .random _ (fun i => (cold_right v LX LY L _).trans (h i)) hb.right fun i => ?_
  rw [← e i]
  funext ⟨j,k⟩
  simp [Matrix.mulVec, dotProduct, tmul, Matrix.one_apply, Fintype.sum_prod_type,
    Finset.sum_mul, mul_assoc]

lemma translate (D : Transform v c t LY y LX x d) (h : Stable v) (z : Plane) :
    Transform v c t (LY.map (z + ·)) y (LX.map (z + ·)) x d := by
  obtain ⟨M,hM,hb,e⟩ := D
  refine .random _ (fun i => ?_) hb e
  rw [← Layout.map_prod, cold, h]
  exact hM i

end Transform
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
