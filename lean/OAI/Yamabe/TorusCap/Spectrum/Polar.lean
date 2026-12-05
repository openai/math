module

public import OAI.Yamabe.TorusCap.SpectrumFiniteProjections
public import OAI.Yamabe.TorusCap.Spectrum.OperatorSign

namespace OAI

/-!
# Moving spectral projections

Abstract argument for a family of self-adjoint operators given in finite
blocks. We assume a normalization (positive rescaling on each block)
identifying these with bounded self-adjoint operators, involutive modulo
compacts, varying analytically in norm. We derive a spectral gap locally
off the soft space, and analytic dependence of the sign there.

Blocks may be redundant! We use adjoints of block extraction to argue
on block adjoint eigenvectors, valid also in this case.
-/

namespace Yamabe.TorusCap.Spectrum
public noncomputable section

open Index Filter
open scoped RealInnerProductSpace Topology

variable {ι E V X : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma inner_move {f : E →L[ℝ] E} (h : f.IsSymmetric) (x y) :
    ⟪f x, y⟫ = ⟪x, f y⟫ := h x y

structure Polar (b : ι → E →L[ℝ] V) (D : X → ι → V →L[ℝ] V)
    (w : ι → ℝ) (q s a : X → E →L[ℝ] E) : Prop where
  ext : ∀ {x y}, (∀ i, b i x = b i y) → x = y
  sym : ∀ t i, (D t i).IsSymmetric
  pos : ∀ i, 0 < w i
  sym_q : ∀ t, (q t).IsSymmetric
  sym_s : ∀ t, (s t).IsSymmetric
  block_q : ∀ t i x, b i (q t x) = w i • D t i (b i x)
  block_s : ∀ t i x, b i (s t x) = spectralProjection (D t i) {0} (b i x)
  block_a : ∀ t i x, b i (a t x) =
    spectralProjection (D t i) (Set.Ioi 0) (b i x) - spectralProjection (D t i) (Set.Iio 0) (b i x)
  comm : ∀ t r x, q t (s r x) = s r (q t x)
  sq : ∀ t, (q t)^2 ≈ₖ 1
  analytic : ∀ t, AnalyticAt ℝ q t

namespace Polar

variable {b : ι → E →L[ℝ] V} {D : X → ι → V →L[ℝ] V} {w : ι → ℝ}
  {q s a : X → E →L[ℝ] E} (p : Polar b D w q s a)
include p

lemma q_lowMode (t x) : q t (s t x) = 0 :=
  p.ext fun i => by rw [p.block_q, p.block_s, apply_spectralProjection_zero (p.sym _ _), smul_zero, map_zero]

lemma fixed {t x} (h : q t x = 0) : s t x = x := by
  refine p.ext fun i => ?_
  rw [p.block_s, spectralProjection_zero_mem (p.sym _ _)]
  have e := p.block_q t i x
  rw [h, map_zero] at e
  exact (smul_eq_zero.mp e.symm).resolve_left (p.pos i).ne'

lemma lowMode_lowMode (t x) : s t (s t x) = s t x := p.fixed (p.q_lowMode ..)

lemma compact_lowMode (t) : s t ≈ₖ 0 := by
  have hm := mod_mul (p.sq t).symm (CompactDifference.rfl (s t))
  rw [one_mul] at hm
  have hz : q t ^ 2 * s t = 0 := ContinuousLinearMap.ext fun x => by
    simp [pow_two, p.q_lowMode]
  rw [hz] at hm
  exact hm

lemma finite (t) : FiniteDimensional ℝ (s t).range :=
  finite_compact_proj (p.compact_lowMode t).isCompact (p.lowMode_lowMode t)

lemma eigen_a {t x} {μ : ℝ} (h : q t x = μ • x) (hne : μ ≠ 0) :
    a t x = if 0 < μ then x else -x := by
  refine p.ext fun i => ?_
  have hx : D t i (b i x) = ((w i)⁻¹ * μ) • b i x := by
    rw [mul_smul, ← map_smul, ← h, p.block_q, inv_smul_smul₀ (p.pos i).ne']
  classical
  rw [p.block_a, spectralProjection_eigen (p.sym _ _) hx, spectralProjection_eigen (p.sym _ _) hx]
  simp only [Set.mem_Ioi, Set.mem_Iio]
  rcases hne.lt_or_gt with hlt|hgt
  · have hl := mul_neg_of_pos_of_neg (inv_pos.mpr (p.pos i)) hlt
    rw [ite_eq_right hl.not_gt, ite_eq_left hl, ite_eq_right hlt.not_gt, zero_sub, map_neg]
  · have hg := mul_pos (inv_pos.mpr (p.pos i)) hgt
    rw [ite_eq_left hg, ite_eq_right hg.not_gt, ite_eq_left hgt, sub_zero]

local notation "EndE" => E →L[ℝ] E
local notation:max "W" t:arg r:arg => (q t + s r : EndE)
local notation:max "H" r:arg => (1 - s r : EndE)

lemma H_sym (r) : (H r).IsSymmetric :=
  LinearMap.IsSymmetric.sub (fun _ _ => rfl) (p.sym_s r)

lemma lowMode_H (r x) : s r (H r x) = 0 := by
  rw [sub_apply, one_apply_eq_self, map_sub, p.lowMode_lowMode, sub_self]

lemma q_H (t r x) : q t (H r x) = H r (q t x) := by simp [p.comm]

lemma W_sym (t r) : (W t r).IsSymmetric := (p.sym_q t).add (p.sym_s r)

lemma W_H (t r x) : W t r (H r x) = q t (H r x) := by rw [add_apply, p.lowMode_H, add_zero]

lemma lowMode_W (t x) : s t (W t t x) = s t x := by
  rw [add_apply, map_add, p.lowMode_lowMode, ← p.comm, p.q_lowMode, zero_add]

lemma mod_W (t r) : W t r ≈ₖ q t :=
  (CompactDifference.add (.rfl _) (p.compact_lowMode r)).trans (.of_eq (add_zero _))

lemma W_sq (t r) : (W t r)^2 ≈ₖ 1 :=
  (mod_pow (p.mod_W ..) 2).trans (p.sq t)

lemma W_analytic (r) : AnalyticAt ℝ (fun t => W t r) r :=
  (p.analytic r).add analyticAt_const

variable [CompleteSpace E]

lemma bijective (t) : Function.Bijective (W t t) := by
  apply bijective_sq_mod_compact (p.W_sq t t).symm
  intro x hx
  have sx : s t x = 0 := by rw [← p.lowMode_W, hx, map_zero]
  rw [add_apply, sx, add_zero] at hx
  exact (p.fixed hx).symm.trans sx

lemma solve {t x} (h : s t x = 0) : ∃ y, q t y = x := by
  obtain ⟨y, rfl⟩ := (p.bijective t).surjective x
  rw [p.lowMode_W] at h
  exact ⟨y, by rw [add_apply, h, add_zero]⟩

lemma lower (r) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t in 𝓝 r,
    ∀ x, δ * ‖H r x‖ ≤ ‖q t (H r x)‖ := by
  obtain ⟨δ, hδ, h⟩ := eventually_boundedBelow (p.bijective r)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [(p.W_analytic r).continuousAt.eventually h] with t ht x
  rw [← p.W_H]
  exact ht _

lemma persistence (r) : ∀ᶠ t in 𝓝 r, ∀ x, s t (s r x) = s t x := by
  obtain ⟨δ, hδ, h⟩ := p.lower r
  filter_upwards [h] with t ht x
  refine ext_inner_right ℝ fun y => ?_
  have e : s r (s t y) = s t y := by
    have hy := ht (s t y)
    rw [p.q_H, p.q_lowMode, map_zero, norm_zero] at hy
    by_contra! hn
    exact (mul_pos hδ (norm_pos_iff.mpr (sub_ne_zero.mpr hn.symm))).not_ge hy
  rw [inner_move (p.sym_s t), inner_move (p.sym_s t), inner_move (p.sym_s r), e]

open ContinuousLinearMap (adjoint_inner_left adjoint_inner_right)

lemma adj_eigen {t i v} {μ : ℝ} (hv : D t i v = μ • v) :
    q t ((b i).adjoint v) = (w i * μ) • (b i).adjoint v := by
  refine ext_inner_right ℝ fun x => ?_
  rw [inner_move (p.sym_q t), adjoint_inner_left, p.block_q, real_inner_smul_right,
    ← inner_move (p.sym t i), hv, real_inner_smul_left, real_inner_smul_left,
    adjoint_inner_left, mul_assoc]

lemma eigen_ext (t) (f g : EndE)
    (h : ∀ x (μ : ℝ), q t x = μ • x → f x = g x) : f = g := by
  refine ContinuousLinearMap.adjoint.injective (ContinuousLinearMap.ext fun y =>
    p.ext fun i => ext_inner_left ℝ fun v => ?_)
  refine eigen_induction (p.sym t i) v ?_ ?_
  · intro z μ hz
    rw [← adjoint_inner_left, ← adjoint_inner_left (b i),
      adjoint_inner_right, adjoint_inner_right, h _ _ (p.adj_eigen hz)]
  · intro u z hu hz; rw [inner_add_left, hu, hz, inner_add_left]

lemma gap (r) (hw : ∀ i, w i ≤ 1) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t in 𝓝 r,
    ∀ x, s r x = 0 → ∀ i v (μ : ℝ), D t i v = μ • v → |μ| < δ →
      ⟪b i x, v⟫ = 0 := by
  obtain ⟨δ, hδ, h⟩ := p.lower r
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h] with t ht x hx i v μ hv hμ
  have e : H r ((b i).adjoint v) = 0 := by
    have h' := ht ((b i).adjoint v)
    rw [p.q_H, p.adj_eigen hv, map_smul, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (p.pos i)] at h'
    by_contra hn
    exact lt_irrefl δ <| calc
      _ ≤ w i * |μ| := le_of_mul_le_mul_right h' (norm_pos_iff.mpr hn)
      _ ≤ |μ| := mul_le_of_le_one_left (abs_nonneg _) (hw i)
      _ < δ := hμ
  have hx' : H r x = x := by simp [hx]
  rw [← adjoint_inner_right, ← hx', inner_move (p.H_sym r), e, inner_zero_right]

lemma formula {t r} {c : ℝ} (hc : 0 < c) (h : ‖(c • W t r)^2 - 1‖ < 1) :
    signNear (c • W t r) * H r = a t * H r := by
  apply p.eigen_ext t
  intro x μ hx
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  by_cases e : H r x = 0
  · rw [e, map_zero, map_zero]
  have hq : q t (H r x) = μ • H r x := by rw [p.q_H, hx, map_smul]
  have hw : (c • W t r : EndE) (H r x) = (c * μ) • H r x := by
    rw [smul_apply, p.W_H, hq, smul_smul]
  have hμ : μ ≠ 0 := by
    have hl := (eigen_bound (eigen_sq_sub hw) e).trans_lt h
    intro hz; simp [hz] at hl
  rw [signNear_eigen h hw, p.eigen_a hq hμ]
  simp only [mul_pos_iff_of_pos_left hc]

lemma analytic_a (r) : AnalyticAt ℝ (fun t => a t * H r) r := by
  obtain ⟨c, hc, -, h⟩ := rescale (p.W_sym r r) (p.bijective r)
  have ha : AnalyticAt ℝ (fun t => c • W t r) r :=
    (analyticAt_const (v := c)).smul (p.W_analytic r)
  apply (((signNear_analyticAt h).comp (f := fun t => c • W t r) ha).mul (analyticAt_const (v := H r))).congr
  filter_upwards [((ha.continuousAt.pow 2).sub continuousAt_const).norm.eventually
    (gt_mem_nhds h)] with t ht
  exact p.formula hc ht

lemma mod_a (t) : a t ≈ₖ q t := by
  obtain ⟨c, hc, hc', h⟩ := rescale (p.W_sym t t) (p.bijective t)
  have hh : H t ≈ₖ 1 :=
    ((CompactDifference.rfl _).sub (p.compact_lowMode t)).trans (.of_eq (sub_zero _))
  calc
    _ = a t * 1 := (mul_one _).symm
    _ ≈ₖ a t * H t := mod_mul (.rfl _) hh.symm
    _ = _ := (p.formula hc h).symm
    _ ≈ₖ q t * 1 := mod_mul
      ((mod_signNear (p.W_sq t t) hc hc' h).trans (p.mod_W ..)) hh
    _ = q t := mul_one _

end Polar
end
end Yamabe.TorusCap.Spectrum

end OAI
