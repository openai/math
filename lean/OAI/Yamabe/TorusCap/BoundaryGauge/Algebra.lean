module
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Banach

namespace OAI

/-!
# Fourier-mode covariant Poincaré inequality

Algebra used in boundary slice uniqueness. On the space of Fourier pairs,
the derivative ∇ᵢ acts by a skew operator `f • J + S i` where f is the
frequency in direction i, J is an isometric complex structure and S i
doesn't depend on frequency. The energy ∑ ‖∇ᵢX‖²=−⟨X,∆X⟩ is bounded by a
uniform constant times ‖∆X‖². (No commutation assumptions needed.)

Also: Hilbert–Schmidt inner product space via columns in an ONB.
-/

public section
noncomputable section
namespace Yamabe.TorusCap.BoundaryGauge

open Filter
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[expose] def Skew (A : E →L[ℝ] E) : Prop :=
  ∀ x y : E, ⟪A x, y⟫ = -⟪x, A y⟫

theorem Skew.add {A B : E →L[ℝ] E} (hA : Skew A) (hB : Skew B) : Skew (A+B) := by
  intro x y
  rw [add_apply, add_apply,
    inner_add_left, inner_add_right, hA, hB, neg_add]

theorem Skew.smul {A : E →L[ℝ] E} (hA : Skew A) (c : ℝ) : Skew (c • A) := by
  intro x y
  rw [smul_apply, smul_apply,
    real_inner_smul_left, real_inner_smul_right, hA, mul_neg]

namespace Symbol

variable {ι : Type} [Fintype ι]

private def lap (P : ι → E →L[ℝ] E) : E →L[ℝ] E :=
  ∑ i, P i ∘L P i

private theorem lap_apply (P : ι → E →L[ℝ] E) (x : E) :
    lap P x = ∑ i, P i (P i x) := by
  simp only [lap, sum_apply, ContinuousLinearMap.comp_apply]

variable {P : ι → E →L[ℝ] E}

private theorem lap_self (h : ∀ i, Skew (P i)) (x y) :
    ⟪lap P x, y⟫ = ⟪x, lap P y⟫ := by
  rw [lap_apply, lap_apply, sum_inner, inner_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [h i, h i, neg_neg]

private theorem energy (h : ∀ i, Skew (P i)) (x) :
    ∑ i, ‖P i x‖^2 = -⟪x, lap P x⟫ := by
  rw [lap_apply, inner_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [← real_inner_self_eq_norm_sq, h i]

private theorem energy_le (h : ∀ i, Skew (P i)) {x y} (he : lap P y = lap P x) :
    ∑ i, ‖P i x‖^2 ≤ ‖y‖ * ‖lap P x‖ := by
  rw [energy h x, ← he, ← lap_self h, real_inner_comm, he]
  exact (neg_le_abs _).trans (abs_real_inner_le_norm ..)

private def Gap (P : ι → E →L[ℝ] E) (C : ℝ) : Prop :=
  ∀ x, ∑ i, ‖P i x‖^2 ≤ C * ‖lap P x‖^2

private theorem gap_mono {C C' : ℝ} (h : Gap P C) (hle : C ≤ C') :
    Gap P C' :=
  fun x => (h x).trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _))

private theorem exists_gap [FiniteDimensional ℝ E] (h : ∀ i, Skew (P i)) :
    ∃ C, Gap P C := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : CompleteSpace ((lap P).toLinearMap.range) := FiniteDimensional.complete ℝ _
  obtain ⟨C, -, hC⟩ := (lap P).rangeRestrict.exists_preimage_norm_le (by
    rintro ⟨z, y, rfl⟩
    exact ⟨y, rfl⟩)
  refine ⟨C, fun x => ?_⟩
  obtain ⟨y, hy, hle⟩ := hC ((lap P).rangeRestrict x)
  rw [sq ‖lap P x‖, ← mul_assoc]
  exact (energy_le h (x := x) (y := y) (congrArg Subtype.val hy)).trans
    (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

private theorem gap_high (h : ∀ i, Skew (P i)) (i : ι)
    (hP : ∀ x, ‖x‖ ≤ ‖P i x‖) :
    Gap P 1 := by
  intro x
  rw [one_mul, sq ‖lap P x‖]
  have h' := energy_le h (x := x) rfl
  refine h'.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rcases (norm_nonneg x).eq_or_lt with hx | hx
  · exact hx ▸ norm_nonneg _
  apply le_of_mul_le_mul_left _ hx
  rw [← sq]
  exact (pow_le_pow_left₀ hx.le (hP x) _).trans
    ((Finset.single_le_sum (f := fun j => ‖P j x‖^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans h')

private theorem bound {J : E →L[ℝ] E} (hJ : ∀ x, ‖J x‖ = ‖x‖)
    (S : E →L[ℝ] E) {f : ℝ} (hf : 1 + ‖S‖ ≤ |f|) (x) :
    ‖x‖ ≤ ‖(f • J + S) x‖ := by
  rw [add_apply, smul_apply]
  have hl := norm_sub_le (f • J x + S x) (S x)
  rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, hJ] at hl
  have hm := mul_le_mul_of_nonneg_right hf (norm_nonneg x)
  rw [add_mul, one_mul] at hm
  linarith only [hl, hm, S.le_opNorm x]

private theorem exists_gap_uniform [FiniteDimensional ℝ E]
    {K : Type} (P : K → ι → E →L[ℝ] E) (h : ∀ k i, Skew (P k i))
    (hh : ∀ᶠ k in cofinite, ∃ i, ∀ x, ‖x‖ ≤ ‖P k i x‖) :
    ∃ C > 0, ∀ k, Gap (P k) C := by
  have hh' : ∀ᶠ k in cofinite, Gap (P k) 1 := by
    filter_upwards [hh] with k ⟨i, hi⟩
    exact gap_high (h k) i hi
  choose C hC using fun k => exists_gap (h k)
  have hfin : {k | Gap (P k) 1}ᶜ.Finite := mem_cofinite.mp hh'
  obtain ⟨D, hD⟩ := (hfin.image C).bddAbove
  refine ⟨max 1 D, zero_lt_one.trans_le (le_max_left ..), fun k => ?_⟩
  by_cases hk : Gap (P k) 1
  · exact gap_mono hk (le_max_left ..)
  · exact gap_mono (hC k) ((hD ⟨k, hk, rfl⟩).trans (le_max_right 1 D))

/-- Fourier-mode Poincaré inequality. -/
theorem uniform [FiniteDimensional ℝ E] {K : Type} {P : K → ι → E →L[ℝ] E}
    {J : E →L[ℝ] E} {S : ι → E →L[ℝ] E} {f : K → ι → ℝ}
    (hP : ∀ k i, P k i = f k i • J + S i)
    (hJ : Skew J) (hJn : ∀ x, ‖J x‖ = ‖x‖)
    (hS : ∀ i, Skew (S i))
    (hf : Tendsto (fun k => ∑ i, (f k i)^2) cofinite atTop) :
    ∃ C > 0, ∀ k x, ∑ i, ‖P k i x‖^2 ≤ C * ‖∑ i, P k i (P k i x)‖^2 := by
  have hp k i : Skew (P k i) := by rw [hP]; exact (hJ.smul _).add (hS i)
  obtain ⟨C, hC, h⟩ := exists_gap_uniform P hp (by
    filter_upwards [hf.eventually (eventually_gt_atTop (∑ i, (1 + ‖S i‖)^2))] with k hk
    have : ∃ i, 1 + ‖S i‖ ≤ |f k i| := by
      by_contra! hn
      exact hk.not_ge (Finset.sum_le_sum fun i _ => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hn i).le _)
    obtain ⟨i, hi⟩ := this
    exact ⟨i, fun x => by rw [hP]; exact bound hJn (S i) hi x⟩)
  exact ⟨C, hC, fun k x => by rw [← lap_apply]; exact h k x⟩

end Symbol

namespace HS

abbrev Cols (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  PiLp 2 (fun _ : Fin (Module.finrank ℝ E) => E)

variable [FiniteDimensional ℝ E]

def lift (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    (E →L[ℝ] E) ≃L[ℝ] Cols E :=
  (LinearMap.toContinuousLinearMap.symm.trans
    (((stdOrthonormalBasis ℝ E).toBasis.constr ℝ).symm.trans
      (WithLp.linearEquiv 2 ℝ _).symm)).toContinuousLinearEquiv

private theorem lift_apply (X : E →L[ℝ] E) (i) :
    lift E X i = X (stdOrthonormalBasis ℝ E i) := by
  exact (stdOrthonormalBasis ℝ E).toBasis.constr_symm_apply ℝ X.toLinearMap i

private theorem inner_lift (X Y : E →L[ℝ] E) :
    ⟪lift E X, lift E Y⟫ =
      ∑ i, ⟪X (stdOrthonormalBasis ℝ E i), Y (stdOrthonormalBasis ℝ E i)⟫ := by
  simp only [PiLp.inner_apply, lift_apply]

private theorem skew_left {A : E →L[ℝ] E} (hA : Skew A) (X Y) :
    ⟪lift E (A*X), lift E Y⟫ = -⟪lift E X, lift E (A*Y)⟫ := by
  rw [inner_lift, inner_lift, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  simp only [mul_apply_eq_comp]
  exact fun _ _ => hA _ _

private theorem skew_right {A : E →L[ℝ] E} (hA : Skew A) (X Y) :
    ⟪lift E (X*A), lift E Y⟫ = -⟪lift E X, lift E (Y*A)⟫ := by
  simp only [inner_lift, mul_apply_eq_comp]
  let b := stdOrthonormalBasis ℝ E
  have exp i : A (b i) = ∑ j, ⟪b j, A (b i)⟫ • b j := (b.sum_repr' _).symm
  calc
    _ = ∑ i, ∑ j, ⟪b j, A (b i)⟫ * ⟪X (b j), Y (b i)⟫ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs => rw [exp i]
      simp only [map_sum, map_smul, sum_inner, real_inner_smul_left, b]
    _ = -(∑ j, ⟪X (b j), Y (A (b j))⟫) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      conv_rhs => rw [exp j]
      rw [map_sum, inner_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, real_inner_smul_right, real_inner_comm, hA, neg_mul]

/-- The commutator on endomorphisms is skew after lifting to Hilbert–Schmidt space. -/
theorem skew_comm {A : E →L[ℝ] E} (hA : Skew A) (X Y) :
    ⟪lift E (A*X-X*A), lift E Y⟫ = -⟪lift E X, lift E (A*Y-Y*A)⟫ := by
  rw [map_sub, map_sub, inner_sub_left, inner_sub_right, skew_left hA, skew_right hA]
  abel

end HS
end Yamabe.TorusCap.BoundaryGauge

end

end

end OAI
