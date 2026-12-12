module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VDefs
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VFlag
import OAI.NumberTheory.Transcendence.Groups.RationalPoint
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.RingTheory.Localization.Integer

/-!
# Bounding integral Hodge classes by sector estimates on the metric

The rational basis and strong weight estimate will be crucial here.
-/

@[expose] public noncomputable section

open Asymptotics Matrix Filter Topology
open scoped Matrix.Norms.Operator

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec

variable {n : Type} [DecidableEq n] [Fintype n] {B : Pairing n}

namespace Sector

open Groups

/-- Coefficientwise metric asymptotics, in a rational basis with scales of
product one. After dividing by the scale of the column alone we still have
convergence. -/
def MetricLimit {α : Type} (l : Filter α) (H : α → Mat n) : Prop :=
  ∃ S : Mat n, IsUnit S ∧ IsRationalPoint ℚ S ∧
    ∃ D : α → n → ℝ, (∀ᶠ a in l, (∀ i, 0 < D a i) ∧ ∏ i, D a i = 1) ∧
      ∀ i, ∃ x, Tendsto (fun a => (D a i)⁻¹ • (H a *ᵥ S.col i)) l (𝓝 x)

omit [DecidableEq n] [Fintype n] in
private lemma adj_rat {S : Mat n} (h : IsRationalPoint ℚ S) : IsRationalPoint ℚ Sᴴ := by
  obtain ⟨A,rfl⟩ := isRationalPoint_matrix_iff_range.mp h
  refine isRationalPoint_matrix_iff_range.mpr ⟨Aᵀ, ?_⟩
  ext
  simp

private def Whole (v : n → ℂ) : Prop := ∀ i, ∃ k : ℤ, ↑k = v i

omit [DecidableEq n] in
private lemma discrete {M : Mat n} (h : IsRationalPoint ℚ M) (i : n) :
    ∃ c : ℝ, 0 < c ∧ ∀ v, Whole v →
      ‖(M *ᵥ v) i‖ ≤ c * ‖(M *ᵥ v) i‖ ^ 2 := by
  obtain ⟨A, hA⟩ := isRationalPoint_matrix_iff_range.mp h
  obtain ⟨⟨b, hb⟩, hb'⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) (A i)
  have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hb
  refine ⟨‖(b : ℂ)‖, norm_pos_iff.mpr hb0, fun v hv => ?_⟩
  by_cases he : (M *ᵥ v) i = 0
  · simp [he]
  rw [sq, ← mul_assoc, ← norm_mul]
  apply le_mul_of_one_le_left (norm_nonneg _)
  have : (b : ℂ) * (M *ᵥ v) i ∈ (Int.castRingHom ℂ).range := by
    rw [← hA, mulVec, dotProduct, Finset.mul_sum]
    apply sum_mem
    intro j _
    rw [← mul_assoc]
    refine mul_mem ?_ (hv j)
    obtain ⟨k, hk⟩ := hb' j
    refine ⟨k, ?_⟩
    simpa using congrArg (algebraMap ℚ ℂ) hk
  obtain ⟨k, hk⟩ := this
  change (k : ℂ) = _ at hk
  rw [← hk, Complex.norm_intCast]
  have kne : k ≠ 0 := by exact_mod_cast hk.trans_ne (mul_ne_zero hb0 he)
  exact_mod_cast (by have := abs_pos.mpr kne; omega : (1 : ℤ) ≤ |k|)

open scoped ComplexOrder

omit [DecidableEq n] in
private lemma cs {M : Mat n} (h : M.PosSemidef) (x y : n → ℂ) :
    ‖star x ⬝ᵥ M *ᵥ y‖ ^ 2 ≤ (star x ⬝ᵥ M *ᵥ x).re * (star y ⬝ᵥ M *ᵥ y).re := by
  let := M.toSeminormedAddCommGroup h
  let := M.toInnerProductSpace h
  have e (x y) : star x ⬝ᵥ M *ᵥ y = inner ℂ x y := dotProduct_comm ..
  rw [e, e, e, show Complex.re = RCLike.re from rfl, inner_self_eq_norm_sq,
    inner_self_eq_norm_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm x y) _

variable {α : Type} {l : Filter α}

omit [DecidableEq n] in
/-- Discreteness improves Cauchy-Schwarz from a bound involving the *square root*
of the scale to one involving the scale itself. -/
private lemma dual_bound {H : α → Mat n} {D : α → ℝ} {s : n → ℂ} {v : α → n → ℂ}
    {m c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ a in l, 0 < D a ∧ (H a).PosSemidef ∧
      (star (v a) ⬝ᵥ H a *ᵥ v a).re ≤ m ∧
      ‖star s ⬝ᵥ H a *ᵥ v a‖ ≤ c * ‖star s ⬝ᵥ H a *ᵥ v a‖ ^ 2)
    (hlim : ∃ x, Tendsto (fun a => (D a)⁻¹ • (H a *ᵥ s)) l (𝓝 x)) :
    (fun a => (D a)⁻¹ • (star s ⬝ᵥ H a *ᵥ v a)) =O[l] fun _ => (1:ℝ) := by
  obtain ⟨x,hx⟩ := hlim
  have hx' : Tendsto (fun a => c * ((star s ⬝ᵥ ((D a)⁻¹ • (H a *ᵥ s))).re * m))
      l (𝓝 (c * ((star s ⬝ᵥ x).re * m))) :=
    (show Continuous (fun y => c * ((star s ⬝ᵥ y).re * m)) by unfold dotProduct; fun_prop)
      |>.continuousAt |>.tendsto |>.comp hx
  refine .trans ?_ (hx'.isBigO_one ℝ)
  apply IsBigO.of_bound 1
  filter_upwards [h] with a ha
  obtain ⟨hD,hH,hn,hZ⟩ := ha
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (D a)⁻¹), one_mul, dotProduct_smul,
    Complex.real_smul, Complex.re_ofReal_mul, mul_assoc, mul_left_comm c]
  refine le_trans ?_ (le_abs_self _)
  refine mul_le_mul_of_nonneg_left (hZ.trans ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left
    ((cs hH _ _).trans (mul_le_mul_of_nonneg_left hn (hH.re_dotProduct_nonneg s))) hc.le

omit [DecidableEq n] in
private lemma mulVec_bound {M : α → Mat n} {A : Mat n} {v : α → n → ℂ}
    (h : Tendsto M l (𝓝 A)) (hv : v =O[l] fun _ => (1:ℝ)) :
    (fun a => M a *ᵥ v a) =O[l] fun _ => (1:ℝ) := by
  have h' := (h.isBigO_one ℝ).norm_left.mul hv.norm_left
  simp only [one_mul] at h'
  refine .trans ?_ h'
  refine IsBigO.of_bound 1 (Eventually.of_forall fun a => ?_)
  rw [one_mul]
  exact (linfty_opNorm_mulVec _ _).trans (le_abs_self _)

private lemma of_mulVec_bound [l.NeBot] {M : α → Mat n} {A : Mat n} {d : ℝ}
    {v : α → n → ℂ}
    (h : Tendsto M l (𝓝 A)) (hd : 0 < d) (hdet : ∀ᶠ a in l, ‖(M a).det‖ = d)
    (hv : (fun a => M a *ᵥ v a) =O[l] fun _ => (1:ℝ)) :
    v =O[l] fun _ => (1:ℝ) := by
  have he : ‖A.det‖ = d := tendsto_nhds_unique_of_eventuallyEq
    ((continuous_id.matrix_det.continuousAt.tendsto.comp h).norm)
    tendsto_const_nhds hdet
  have hI := continuousAt_matrix_inv A (by
    rw [show (Ring.inverse : ℂ → ℂ) = _ from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ (norm_pos_iff.mp (he.symm ▸ hd)))
  refine (mulVec_bound (hI.tendsto.comp h) hv).congr' ?_ .rfl
  filter_upwards [hdet] with a ha
  have hu : IsUnit (M a) := (isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (norm_pos_iff.mp (ha.symm ▸ hd)))
  simp [mulVec_mulVec, mat_inv_mul hu]

omit [DecidableEq n] [Fintype n] in
private lemma whole_star {x : n → ℂ} (h : Whole x) : star x = x := by
  ext i
  obtain ⟨k,hk⟩ := h i
  simp [← hk]

private lemma MetricLimit.bound [l.NeBot] {F : α → Filtration n}
    (h : MetricLimit l (fun a => B.H (F a)))
    (hQ : B.IsRat) (hp : ∀ᶠ a in l, B.Pure (F a)) {v : α → n → ℂ} {m : ℝ}
    (hv : ∀ᶠ a in l, v a ∈ F a 0 ∧ Whole (v a) ∧ (star (v a) ⬝ᵥ B.Q *ᵥ v a).re ≤ m) :
    v =O[l] fun _ => (1:ℝ) := by
  let H a := B.H (F a)
  obtain ⟨S,hS,hR,D,hD,hL⟩ := h
  choose x hx using hL
  let d a i : ℂ := ↑((D a i)⁻¹ : ℝ)
  let M a := diagonal (d a) * (Sᴴ * H a)
  let A := Matrix.of fun i j => star (x i j)
  apply of_mulVec_bound (M := M) (A := A) (d := ‖S.det‖ * ‖B.Q.det‖)
  · refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    refine ((tendsto_pi_nhds.mp (hx i) j).star).congr' ?_
    filter_upwards [hp] with a ha
    dsimp only [M]
    have he : Sᴴ * H a = (H a * S)ᴴ := by
      rw [conjTranspose_mul, show (H a)ᴴ = _ from ha.positive.H_herm]
    rw [diagonal_mul, he, conjTranspose_apply, Pi.smul_apply, star_smul, star_trivial]
    exact Complex.real_smul ..
  · exact mul_pos (norm_pos_iff.mpr ((isUnit_iff_isUnit_det _).mp hS).ne_zero)
      (norm_pos_iff.mpr ((isUnit_iff_isUnit_det _).mp B.isUnit).ne_zero)
  · filter_upwards [hp, hD] with a ha hD'
    have hd : ∏ i, d a i = 1 := by
      simp only [d, ← Complex.ofReal_prod, Finset.prod_inv_distrib, hD'.2, inv_one, Complex.ofReal_one]
    dsimp only [M]
    rw [det_mul, det_diagonal, hd, one_mul, det_mul, det_conjTranspose,
      norm_mul, norm_star, show ‖(H a).det‖ = _ from ha.positive.H_det]
  · refine isBigO_pi.mpr fun i => ?_
    obtain ⟨c,hc,hZ⟩ := discrete ((adj_rat hR).mul hQ) i
    simp_rw [M, ← mulVec_mulVec, mulVec_diagonal, d, ← Complex.real_smul]
    refine dual_bound (H := H) (m := m) (s := S.col i) hc ?_ ⟨x i, hx i⟩
    filter_upwards [hp, hv, hD] with a ha hv' hD'
    rw [show H a *ᵥ v a = _ from
      ha.H_zero hv'.1 (by rw [whole_star hv'.2.1]; exact hv'.1)]
    specialize hZ _ hv'.2.1
    rw [← mulVec_mulVec] at hZ
    exact ⟨hD'.1 i, ha.positive.posDef.posSemidef, hv'.2.2, hZ⟩

/-- Uniform sector bound from asymptotic estimates along ultrafilters. -/
theorem classBound_of_metrics {r : Type} [Fintype r]
    {N : r → Mat n} {F : (r → ℂ) → Filtration n}
    (hQ : B.IsRat)
    (hp : ∀ᶠ z in deep r, B.Pure (F z))
    (hh : ∀ {α : Type} (U : Ultrafilter α) (z : α → r → ℂ),
      Tendsto z U (deep r) →
      (∀ᶠ a in U, ∀ i, |(z a i).re| ≤ 1) →
      MetricLimit U (fun a => B.H (F (z a))) ∧
      ∃ A : Mat n, Tendsto
        (fun a => pencil N (z a) - Complex.I • B.A (F (z a))) U (𝓝 A)) :
    B.ClassBound N F := by
  intro m
  by_contra! bad

  have small (a : ℕ) : ∀ᶠ x in deep r, ‖qexp x‖ < 1 / ((a:ℝ) + 1) :=
    (tendsto_zero_iff_norm_tendsto_zero.mp tendsto_comap).eventually
      (gt_mem_nhds (by positivity))
  choose z hz using (fun a : ℕ => ((bad a).and_eventually (small a)).exists)
  choose v hv hw he hb using (fun a => (hz a).1.2)
  let U := Ultrafilter.of (atTop (α := ℕ))
  have ht : Tendsto z U (deep r) :=
    tendsto_comap_iff.mpr (tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero
      (fun _ => norm_nonneg _) (fun a => (hz a).2.le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _))))
  have hp' := ht.eventually hp
  obtain ⟨hm,A,hA⟩ := hh U z ht (Eventually.of_forall fun a => (hz a).1.1)
  have hv' := hm.bound hQ hp' (Eventually.of_forall fun a => ⟨hv a, hw a, he a⟩)
  obtain ⟨c,hc⟩ := hv'.bound
  obtain ⟨d,hd⟩ := (mulVec_bound hA hv').bound
  have hcd : ∀ᶠ (a : ℕ) in U, max c d ≤ (a : ℝ) :=
    (tendsto_natCast_atTop_atTop.mono_left (Ultrafilter.of_le _)).eventually_ge_atTop _
  simp only [norm_one, mul_one] at hc hd
  simp only [max_le_iff] at hcd
  obtain ⟨a,hp₁,hc₁,hd₁,hc₂,hd₂⟩ := (hp'.and (hc.and (hd.and hcd))).exists
  rw [sub_mulVec, smul_mulVec, hp₁.A_zero (hv a) (by rw [whole_star (hw a)]; exact hv a),
    smul_zero, sub_zero] at hd₁
  exact (hb a (hc₁.trans hc₂)).not_ge (hd₁.trans hd₂)

end Sector
end OAI.NumberTheory.Transcendence.MumfordTate.Spec
