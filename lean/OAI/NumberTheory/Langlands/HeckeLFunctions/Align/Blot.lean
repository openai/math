module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Legs
public import OAI.NumberTheory.Langlands.Harmonic.HarmonicPull

/-!
# Aiming error criterion on lists of pure tensors
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Align

open Analysis.Langlands

open scoped PTensor

@[expose] public section

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E]

/-- Twice cross tensor. -/
def spread [NormedSpace ℝ E] (u v : ι → E) : E ⊗π[ℝ] E :=
  ∑ k, 2 • (u k ⊗πₜ[ℝ] v k)

/-- Mixed aiming error. Inputs are squared row errors (defects). -/
def blot (u v : ι → E) (a b : ι → ℝ) : ℝ :=
  ∑ k, 2 * (√(a k) * ‖v k‖ + (‖u k‖ + √(a k)) * √(b k))

lemma blot_nonneg (u v : ι → E) (a b) : 0 ≤ blot u v a b :=
  Finset.sum_nonneg fun _ _ => by positivity

variable {K : Type} [Group K] [TopologicalSpace K] (H : Harmonic K)

/-- Pose target on two legs for mixed tensor. -/
def spray (i : Fin 2) (z : TimeGroup K) : H ⊗π[ℝ] H →L[ℝ] Tens 2 H :=
  PSquare.symm ∘L PTensor.map
    (Legs.single ℝ i ∘L (H.pull z).restrictScalars ℝ) (Legs.single ℝ 1)

lemma spray_tmul (i z u v) : spray H i z (u ⊗πₜ[ℝ] v) =
    PSquare.mul ℝ (Legs.single ℝ i (H.pull z u)) (Legs.single ℝ 1 v) := by
  rw [spray, ContinuousLinearMap.comp_apply,PTensor.map_tmul,PSquare.symm_tmul]; rfl

lemma spray_one (i) : spray H i 1 = Tens.pair i 1 := by
  unfold spray Tens.pair
  rw [H.pull_one]
  rfl

lemma spray_norm (z v) : ‖H.pull z v‖ = √z.scale * ‖v‖ := by
  have h : Real.exp (z.1.toAdd / 2) ^ 2 = z.scale := by
    rw [sq,← Real.exp_add,add_halves]
    rfl
  rw [H.norm_pull,← h, Real.sqrt_sq (by positivity)]

lemma spray_dist (i z s t) :
    dist (spray H i z s) (spray H i z t) ≤ √z.scale * dist s t := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  apply (PSquare.norm_symm_le _).trans
  apply ContinuousLinearMap.le_of_opNorm_le
  refine (PTensor.norm_map_le ..).trans ?_
  nth_rw 1 [← mul_one (√z.scale)]
  gcongr
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
    rw [ContinuousLinearMap.comp_apply,Legs.norm_single]
    exact (spray_norm ..).le
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
    rw [Legs.norm_single,one_mul]

/-- Common aiming error criterion (live and frozen). -/
def Clean (u v : ι → H) (a b : ι → ℝ) (f : TimeGroup K) (t : H ⊗π[ℝ] H) (δ : ℝ) : Prop :=
  ∀ z ∈ ({1,f} : Set _), √z.scale * (blot u v a b + dist (spread u v) t) ≤ δ

lemma offset [NormedSpace ℝ E] (x y u v : E) (a b R S T : ℝ) (ht : 0 ≤ T)
    (ha : dist x u ^ 2 = T * a) (hb : dist y v ^ 2 = b)
    (hu : ‖u‖ = √T * R) (hv : ‖v‖ = S) :
    dist (2 • PSquare.mul ℝ x y) (2 • PSquare.mul ℝ u v) ≤
      √T * (2 * (√a * S + (R + √a) * √b)) := by
  have hx : ‖x - u‖ = √T * √a := by
    rw [← Real.sqrt_mul ht,← ha,Real.sqrt_sq dist_nonneg,dist_eq_norm]
  have hy : ‖y - v‖ = √b := by
    rw [← hb,Real.sqrt_sq dist_nonneg,dist_eq_norm]
  have h : ‖x‖ ≤ ‖u‖ + ‖x - u‖ := by
    simpa using norm_add_le u (x - u)
  rw [dist_eq_norm,← smul_sub]
  refine (norm_nsmul_le ..).trans ?_
  have h' := (norm_add_le (PSquare.mul ℝ (x-u) v) (PSquare.mul ℝ x (y-v))).trans
    (add_le_add (PSquare.norm_mul_le ..) ((PSquare.norm_mul_le ..).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))))
  rw [map_sub,sub_apply,map_sub,sub_add_sub_cancel',
    hx,hy,hu,hv] at h'
  apply (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg 2)).trans
  norm_num
  exact le_of_eq (by ring)

end
end OAI.NumberTheory.Langlands.HeckeLFunctions.Align
