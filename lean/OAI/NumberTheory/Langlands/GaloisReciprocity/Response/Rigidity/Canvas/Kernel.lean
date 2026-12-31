module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity.Canvas.Full.Rotate

/-!
# Bilinearity from two-column rotation
-/

@[expose] public section

noncomputable section

open Filter
open scoped InnerProductSpace Topology
open OAI.Probability.Langlands.Cov

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity

namespace Canvas

open Langlands

variable {ι : Type} [Fintype ι]
    {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    {Y : Type} [MetricSpace Y] [Zero Y] {D : Canvas ι M Y}
    [CompleteSpace Y] [CAT0Cone Y] {e f : Vec ι}

lemma Regular.scale (h : D.Regular) (hp : D.Projective)
    (v : M) (he : ‖e‖ = 1) {a : ℝ} (ha : 0 < a) :
    D.L ((a : ℂ) • v) e = dilate a (D.L v e) := by
  have hm : Tendsto (fun t : ℝ => a * t) atTop atTop :=
    tendsto_id.const_mul_atTop ha
  refine tendsto_nhds_unique_of_eventuallyEq ((h.tendsto _ he).comp hm)
    (tendsto_const_nhds.dilate (h.tendsto v he)) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have eq : (a * t) • e = (a : ℂ) • t • e := by rw [Complex.coe_smul, smul_smul]
  have hane : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [Function.comp_apply, r, r, eq, shift, shift, hp v (unit_scale_ne he ht) hane,
    dilate_coneAdd _ _ ha.le, dilate_dilate _ ha.le ht.le, dilate_dilate _ ha.le ht.le]

namespace Full

variable (h : D.Full)
include h

omit [CAT0Cone Y] in
private lemma phase (v : M) (he : ‖e‖ = 1) {a : ℂ} (ha : ‖a‖ = 1) :
    D.L (a • v) (a • e) = D.L v e := by
  have ha' : ‖a • e‖ = 1 := by rw [norm_smul, ha, he, mul_one]
  have hm : D.minus (a • e) = D.minus e := by
    symm
    apply eq_of_gram
    rw [h.reg.trans.neg he he, h.reg.trans.neg ha' ha', h.reg.trans.neg he ha',
      inner_self, inner_self, inner_smul_right, inner_self, ha', he]
    norm_num [ha]
  refine tendsto_nhds_unique_of_eventuallyEq (h.reg.tendsto _ ha') (h.reg.tendsto v he) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [r, r, smul_comm t a, shift, shift, hm,
    h.projective v (unit_scale_ne he ht) (unit_ne ha)]

private lemma cancel_pair (v w z : M) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (ho : ⟪e, f⟫_ℂ = 0) :
    pairing (coneAdd (D.L v e) (D.L w f)) (D.L z e) ≤ pairing (D.L v e) (D.L z e) := by
  have hf' : ‖-f‖ = 1 := by rwa [norm_neg]
  have ho' : ⟪e, -f⟫_ℂ = 0 := by rw [inner_neg_right, ho, neg_zero]
  let x := D.L v e
  let y := D.L w f
  let n := D.L w (-f)
  let s := coneAdd x y
  have hy : coneAdd y n = 0 := h.reg.opposite w hf
  have hxy : pairing x y = 0 := h.orth _ _ he hf ho
  have hxn : pairing x n = 0 := h.orth _ _ he hf' ho'
  have hnn : pairing n n = pairing y y := (h.reg.norm w hf').trans (h.reg.norm w hf).symm
  have hs : coneAdd s n = x := by
    have hn := pairing_coneAdd_ge y n s
    rw [hy, zero_pairing, pairing_comm y, pairing_comm n] at hn
    have hsx := pairing_coneAdd_ge s n x
    have h1 := pairing_coneAdd_ge x y y
    have h2 := pairing_coneAdd_ge x y x
    have hss : pairing s s = pairing x x + pairing y y + 2 * pairing x y :=
      pairing_coneAdd_self _ _
    apply eq_of_gram
    rw [pairing_coneAdd_self]
    rw [pairing_comm y x] at h2
    rw [pairing_comm n] at hsx
    change _ ≤ pairing s y at h1
    change _ ≤ pairing s x at h2
    linarith only [hsx,h1,h2,hn,hss,hnn,hxy,hxn]
  have hzn : pairing (D.L z e) n = 0 := h.orth _ _ he hf' ho'
  have hp := pairing_coneAdd_ge s n (D.L z e)
  rw [hs, pairing_comm n, hzn, add_zero] at hp
  exact hp

private lemma tilted (v w : M) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (ho : ⟪e, f⟫_ℂ = 0)
    {g} (hg : ‖g‖ = 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a ^ 2 + b ^ 2 = 1) (heq : g = a • e + b • f) :
    a * pairing (D.L v e) (D.L w e) ≤ pairing (D.L v g) (D.L w e) := by
  rw [h.reg.split v he hf ho hg ha hb hs heq]
  refine le_trans ?_ (pairing_coneAdd_ge ..)
  rw [pairing_dilate _ _ ha, pairing_dilate _ _ hb,
    h.orth v w hf he (inner_eq_zero_symm.mp ho), mul_zero, add_zero]

omit h in
private lemma norm_axes {a b : ℝ} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (ho : ⟪e, f⟫_ℂ = 0) :
    ‖a • e + b • f‖ ^ 2 = a ^ 2 + b ^ 2 := by
  apply Complex.ofReal_injective
  rw [← inner_self]
  simp only [inner_add_left, inner_add_right, inner_scale_left, inner_scale_right, ho,
    inner_eq_zero_symm.mp ho, inner_self e, inner_self f, he, hf]
  push_cast
  ring

variable (dim : 4 ≤ Fintype.card ι)
include dim

private lemma superadd (x y z : M) (he : ‖e‖ = 1) :
    pairing (D.L x e) (D.L z e) + pairing (D.L y e) (D.L z e) ≤
      pairing (D.L (x+y) e) (D.L z e) := by
  obtain ⟨f,hf,hof⟩ := exists_aux (fun _ : Fin 1 => e) (by omega)
  have ho := hof 0
  change ⟪e, f⟫_ℂ = 0 at ho
  let a : ℝ := √(1/2)
  have ha : 0 < a := by unfold a; positivity
  have hs : a ^ 2 + a ^ 2 = 1 := by unfold a; rw [Real.sq_sqrt (by norm_num)]; norm_num
  let p := a • e + a • f
  let q := a • e + a • (-f)
  have hn {g} (hg : ‖g‖ = 1) (hg' : ⟪e, g⟫_ℂ = 0) : ‖a • e + a • g‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_axes he hg hg', hs, one_pow])
  have hf' : ‖-f‖ = 1 := by rwa [norm_neg]
  have ho' : ⟪e, -f⟫_ℂ = 0 := by rw [inner_neg_right, ho, neg_zero]
  have hp : ‖p‖ = 1 := hn hf ho
  have hq : ‖q‖ = 1 := hn hf' ho'
  have hpq : ⟪p, q⟫_ℂ = 0 := by
    simp only [p, q, inner_add_left, inner_add_right, inner_scale_left, inner_scale_right,
      inner_neg_right, ho, inner_eq_zero_symm.mp ho, inner_self e, inner_self f, he, hf]
    ring
  have hp' : p = (a : ℂ) • e + (a : ℂ) • f := by simp [p]
  have hq' : q = (a : ℂ) • e + (-(a : ℂ)) • f := by simp [q]
  let b := 2*a
  have hb : 0 < b := by unfold b; positivity
  have hab : a * b = 1 := by unfold b; linear_combination hs
  have rot := h.rotate (x+y) (x-y) he hf ho hp hq hpq hp' hq'
  have bx : (a : ℂ) • (x+y) + (a : ℂ) • (x-y) = (b : ℂ) • x := by
    simp only [b, two_mul, Complex.ofReal_add, smul_add, smul_sub, add_smul]
    abel
  have by' : (a : ℂ) • (x+y) + (-(a : ℂ)) • (x-y) = (b : ℂ) • y := by
    simp only [b, two_mul, Complex.ofReal_add, neg_smul, smul_add, smul_sub, add_smul]
    abel
  rw [bx, by'] at rot
  refine le_trans ?_ (h.cancel_pair (x+y) (x-y) z he hf ho)
  rw [rot]
  refine le_trans ?_ (pairing_coneAdd_ge ..)
  refine le_trans ?_ (add_le_add (h.tilted _ z he hf ho hp ha.le ha.le hs rfl)
    (h.tilted _ z he hf' ho' hq ha.le ha.le hs rfl))
  rw [h.reg.scale h.projective x he hb, h.reg.scale h.projective y he hb,
    pairing_dilate _ _ hb.le, pairing_dilate _ _ hb.le, ← mul_assoc, hab, one_mul,
    ← mul_assoc, hab, one_mul]

omit dim [CAT0Cone Y] in
private lemma neg_dot (z : M) (he : ‖e‖ = 1) :
    pairing (D.L (-z) e) (D.L z e) = -(2 * ‖z‖ ^ 2) := by
  have he' : ‖-e‖ = 1 := by rwa [norm_neg]
  have hm := h.phase z he' (a := -1) (by simp)
  rw [neg_one_smul, neg_one_smul, neg_neg] at hm
  have hd : ⟪-e, e⟫_ℂ = ((-1:ℝ) : ℂ) := by rw [inner_neg_left, inner_self, he]; simp
  rw [hm, h.reg.same z he' he hd]
  ring

private lemma slide (v z : M) (he : ‖e‖ = 1) (t : ℝ) :
    pairing (D.L (v + (t : ℂ) • z) e) (D.L z e) =
      pairing (D.L v e) (D.L z e) + t * (2 * ‖z‖ ^ 2) := by
  have val (s : ℝ) (hs : s ≠ 0) :
      pairing (D.L ((s : ℂ) • z) e) (D.L z e) = s * (2 * ‖z‖ ^ 2) := by
    rcases lt_or_gt_of_ne hs with hs|hs
    · have hp : 0 < -s := neg_pos.mpr hs
      have eq : (s : ℂ) • z = ((-s:ℝ) : ℂ) • (-z) := by simp
      rw [eq, h.reg.scale h.projective (-z) he hp, pairing_dilate _ _ hp.le, h.neg_dot z he,
        neg_mul_neg]
    · rw [h.reg.scale h.projective z he hs, pairing_dilate _ _ hs.le, h.reg.norm z he]
  by_cases ht : t = 0
  · simp [ht]
  have hlo := h.superadd dim v ((t : ℂ) • z) z he
  rw [val t ht] at hlo
  have hhi := h.superadd dim (v + (t : ℂ) • z) (((-t:ℝ) : ℂ) • z) z he
  rw [val (-t) (neg_ne_zero.mpr ht), Complex.ofReal_neg, neg_smul, add_neg_cancel_right] at hhi
  linarith

omit h dim [CompleteSpace Y] in
private lemma signed_sq (x y : Y) (t : ℝ) :
    0 ≤ pairing x x + t ^ 2 * pairing y y - 2 * t * pairing x y := by
  have hp : t * pairing x y ≤ |t| * (dist x 0 * dist y 0) := by
    calc
      _ ≤ |t * pairing x y| := le_abs_self _
      _ = |t| * |pairing x y| := abs_mul ..
      _ ≤ _ := mul_le_mul_of_nonneg_left (abs_pairing_le ..) (abs_nonneg _)
  rw [pairing_self, pairing_self, ← sq_abs t]
  linear_combination 2 * hp + sq_nonneg (dist x 0 - |t| * dist y 0)

private lemma axis (v z : M) (he : ‖e‖ = 1) :
    pairing (D.L v e) (D.L z e) = 2 * (⟪v, z⟫_ℂ).re := by
  let c := pairing (D.L v e) (D.L z e) - 2 * (⟪v, z⟫_ℂ).re
  have hp (t : ℝ) : t * c ≤ ‖v‖ ^ 2 := by
    have sq := signed_sq (D.L (v + (t : ℂ) • z) e) (D.L z e) t
    have re : RCLike.re ((t : ℂ) * ⟪v, z⟫_ℂ) = t * (⟪v, z⟫_ℂ).re := by
      change (_ : ℂ).re = _
      simp
    rw [h.reg.norm _ he, h.reg.norm _ he, h.slide dim v z he, norm_add_sq (𝕜 := ℂ),
      inner_smul_right, re, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs] at sq
    unfold c
    linear_combination sq / 2
  suffices c = 0 by exact sub_eq_zero.mp this
  by_contra hc
  have hh := hp ((‖v‖ ^ 2 + 1) / c)
  rw [div_mul_cancel₀ _ hc] at hh
  linarith

omit h in
private lemma decomp (he : ‖e‖ = 1) (hf : ‖f‖ = 1) {d : ℝ} (hd : ⟪f, e⟫_ℂ = d) :
    ∃ (b : ℝ) (g : Vec ι), 0 ≤ b ∧ ‖g‖ = 1 ∧ ⟪f, g⟫_ℂ = 0 ∧
      d ^ 2 + b ^ 2 = 1 ∧ e = d • f + b • g := by
  let x := e - d • f
  have ho : ⟪f, x⟫_ℂ = 0 := by
    unfold x
    rw [inner_sub_right, hd, inner_scale_right, inner_self, hf]
    simp
  obtain ⟨g,hg,hg',hx⟩ : ∃ g, ‖g‖ = 1 ∧ ⟪f, g⟫_ℂ = 0 ∧ ‖x‖ • g = x := by
    by_cases hx : x = 0
    · obtain ⟨g,hg,hg'⟩ := exists_aux (fun _ : Fin 1 => f) (by omega)
      exact ⟨g,hg,hg' 0,by simp [hx]⟩
    · have hp := norm_pos_iff.mpr hx
      refine ⟨‖x‖⁻¹ • x, ?_, ?_, smul_inv_smul₀ hp.ne' _⟩
      · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hp.ne']
      · rw [inner_scale_right, ho, mul_zero]
  have eq : e = d • f + ‖x‖ • g := by rw [hx]; unfold x; abel
  refine ⟨_,g,norm_nonneg _,hg,hg',?_,eq⟩
  rw [← norm_axes hf hg hg', ← eq, he, one_pow]

omit h dim in
private lemma turn (z : ℂ) : ∃ a : ℂ, ‖a‖ = 1 ∧ a * z = ‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨1, norm_one, by simp [hz]⟩
  exact ⟨‖z‖ / z, by simp [hz], div_mul_cancel₀ _ hz⟩

private lemma tensor_lower (v w : M) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) :
    2 * (⟪v, w⟫_ℂ * ⟪f, e⟫_ℂ).re ≤ pairing (D.L v e) (D.L w f) := by
  obtain ⟨a,ha,hz⟩ := turn ⟪f, e⟫_ℂ
  have he' : ‖a • e‖ = 1 := by rw [norm_smul, ha, he, mul_one]
  obtain ⟨b,g,hb,hg,ho,hs,heq⟩ := decomp dim he' hf
    (d := ‖⟪f, e⟫_ℂ‖) (by rw [inner_smul_right, hz])
  have hp := h.tilted (a • v) w hf hg ho he' (norm_nonneg _) hb hs heq
  rw [h.phase v he ha, h.axis dim _ _ hf] at hp
  have eq : ⟪v, w⟫_ℂ * ⟪f, e⟫_ℂ = ‖⟪f, e⟫_ℂ‖ * ⟪a • v, w⟫_ℂ := by
    rw [← hz, inner_smul_left]
    have hu : (starRingEnd ℂ) a * a = 1 := by rw [Complex.conj_mul', ha]; simp
    linear_combination -⟪v, w⟫_ℂ * ⟪f, e⟫_ℂ * hu
  rw [eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_left_comm]
  exact hp

lemma tensor (v w : M) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) :
    pairing (D.L v e) (D.L w f) = 2 * (⟪v, w⟫_ℂ * ⟪f, e⟫_ℂ).re := by
  refine le_antisymm ?_ (h.tensor_lower dim v w he hf)
  have he' : ‖-e‖ = 1 := by rwa [norm_neg]
  have hlo := h.tensor_lower dim v w he' hf
  rw [inner_neg_right, mul_neg, Complex.neg_re] at hlo
  have hp := pairing_coneAdd_ge (D.L v e) (D.L v (-e)) (D.L w f)
  rw [h.reg.opposite v he, zero_pairing] at hp
  linarith

end Full
end Canvas
end OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity
