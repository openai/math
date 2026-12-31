module

public import OAI.NumberTheory.Langlands.Tensor.Support
import OAI.NumberTheory.Langlands.Tensor.GaussianMore

/-!
# Basic properties of Gaussian mean width

Mono, Minkowski addition, translations, linear isometries,
values for segments and triangles.
-/

public section

open scoped RealInnerProductSpace Pointwise
open ProbabilityTheory MeasureTheory

namespace OAI.NumberTheory.Langlands.Tensor

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {s t : Finset E}

@[simp] theorem meanWidth_empty : meanWidth (∅ : Finset E) = 0 := by
  borelize E
  simp [meanWidth_eq]

theorem meanWidth_le (h : ∀ u, suppFun s u ≤ suppFun t u) :
    meanWidth s ≤ meanWidth t := by
  borelize E
  rw [meanWidth_eq, meanWidth_eq]
  exact mul_le_mul_of_nonneg_left
    (integral_mono (integrable_suppFun s) (integrable_suppFun t) h) (Real.sqrt_nonneg _)

/-- Mean width is preserved under a linear isometric embedding; no surjectivity needed. -/
theorem meanWidth_image_isometry [DecidableEq F] (f : E →ₗᵢ[ℝ] F) (s : Finset E) :
    meanWidth (s.image f) = meanWidth s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  borelize E F
  rw [meanWidth_eq, meanWidth_eq, ← stdGaussian_map_adjoint f,
    integral_map (by fun_prop) (continuous_suppFun s).aestronglyMeasurable]
  have h : suppFun (s.image f) =
      fun u => suppFun s (f.toContinuousLinearMap.adjoint u) := by
    funext u
    rw [suppFun_of_nonempty (hs.image _), Finset.sup'_image, suppFun_of_nonempty hs]
    simp only [Function.comp_def, ContinuousLinearMap.adjoint_inner_left,
      LinearIsometry.coe_toContinuousLinearMap]
  rw [h]

section Ops
variable [DecidableEq E]

theorem meanWidth_neg (s : Finset E) : meanWidth (-s) = meanWidth s :=
  meanWidth_image_isometry (LinearIsometryEquiv.neg ℝ).toLinearIsometry s

theorem meanWidth_add (hs : s.Nonempty) (ht : t.Nonempty) :
    meanWidth (s + t) = meanWidth s + meanWidth t := by
  borelize E
  simp_rw [meanWidth_eq, suppFun_add hs ht]
  rw [integral_add (integrable_suppFun s) (integrable_suppFun t), mul_add]

end Ops

@[simp] theorem meanWidth_singleton (x : E) : meanWidth {x} = 0 := by
  classical
  have hz : meanWidth {(0 : E)} = 0 := by
    borelize E
    simp [meanWidth_eq]
  have h := meanWidth_add (Finset.singleton_nonempty x) (Finset.singleton_nonempty (-x))
  rw [Finset.singleton_add_singleton, add_neg_cancel, hz,
    ← Finset.neg_singleton, meanWidth_neg] at h
  linarith

theorem meanWidth_nonneg (s : Finset E) : 0 ≤ meanWidth s := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · simp
  rw [← meanWidth_singleton x]
  exact meanWidth_le (suppFun_mono (Finset.singleton_nonempty x)
    (Finset.singleton_subset_iff.mpr hx))

theorem meanWidth_mono (h : s ⊆ t) : meanWidth s ≤ meanWidth t := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [meanWidth_empty]; exact meanWidth_nonneg t
  exact meanWidth_le (suppFun_mono hs h)

private theorem unit_real : meanWidth ({0,1} : Finset ℝ) = 1 := by
  simp_rw [meanWidth_eq, suppFun_pair, inner_zero_right, Real.inner_apply, mul_one]
  rw [integral_pos_stdGaussian, mul_inv_cancel₀ (by positivity)]

variable [DecidableEq E]

theorem meanWidth_translate (s : Finset E) (x : E) :
    meanWidth (s.image (· + x)) = meanWidth s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have eq : s.image (· + x) = s + {x} := by
    ext
    simp only [Finset.mem_image, Finset.mem_add, Finset.mem_singleton, exists_eq_left]
  rw [eq, meanWidth_add hs (Finset.singleton_nonempty x),
    meanWidth_singleton, add_zero]

theorem meanWidth_image_smul (s : Finset E) {a : ℝ} (ha : 0 ≤ a) :
    meanWidth (s.image (a • ·)) = a * meanWidth s := by
  borelize E
  simp_rw [meanWidth_eq, suppFun_image_smul s ha]
  rw [integral_const_mul, mul_left_comm]

theorem meanWidth_zero_pair (x : E) : meanWidth {0,x} = ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  let u : E := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx']
  let f : ℝ →ₗᵢ[ℝ] E :=
    { toFun := (· • u)
      map_add' := fun _ _ => add_smul ..
      map_smul' := fun _ _ => mul_smul ..
      norm_map' := fun a => by change ‖a • u‖ = _; rw [norm_smul, hu, mul_one] }
  have h := meanWidth_image_isometry f {0,1}
  rw [unit_real, Finset.image_insert, Finset.image_singleton, map_zero,
    show f 1 = u from one_smul ..] at h
  have h' := meanWidth_image_smul {0,u} (norm_nonneg x)
  rw [h, Finset.image_insert, Finset.image_singleton, smul_zero,
    show ‖x‖ • u = x from smul_inv_smul₀ hx' _, mul_one] at h'
  exact h'

theorem meanWidth_pair (x y : E) : meanWidth {x,y} = dist x y := by
  rw [← meanWidth_translate _ (-x), Finset.image_insert, Finset.image_singleton,
    add_neg_cancel, meanWidth_zero_pair, dist_comm, dist_eq_norm, sub_eq_add_neg]

theorem meanWidth_triple (x y z : E) :
    meanWidth {x,y,z} = (dist x y + dist y z + dist z x) / 2 := by
  let s : Finset E := {x,y,z}
  let t : Finset E := {0,x-y} + {0,y-z} + {0,z-x}
  have h0 (w : E) : ({0,w} : Finset E).Nonempty := Finset.insert_nonempty ..
  have hs : s.Nonempty := Finset.insert_nonempty ..
  have h (u : E) : suppFun (s + -s) u = suppFun t u := by
    rw [suppFun_add hs hs.neg]
    unfold t
    rw [suppFun_add ((h0 _).add (h0 _)) (h0 _), suppFun_add (h0 _) (h0 _)]
    exact suppFun_triple ..
  have e := le_antisymm (meanWidth_le (fun u => (h u).le)) (meanWidth_le (fun u => (h u).ge))
  unfold t at e
  rw [meanWidth_add hs hs.neg, meanWidth_neg,
    meanWidth_add ((h0 _).add (h0 _)) (h0 _), meanWidth_add (h0 _) (h0 _),
    meanWidth_zero_pair, meanWidth_zero_pair, meanWidth_zero_pair] at e
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, ← e, add_self_div_two]

end OAI.NumberTheory.Langlands.Tensor
