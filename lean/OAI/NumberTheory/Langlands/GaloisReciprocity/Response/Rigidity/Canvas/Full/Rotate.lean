module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity.Canvas.Recession
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity.Canvas.CanvasFoot

/-!
# Two-column rotation
-/

@[expose] public section

noncomputable section

open Filter
open scoped InnerProductSpace Topology
open OAI.Probability.Langlands.Cov

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity

namespace Canvas

variable {ι : Type} [Fintype ι]
    {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    {Y : Type} [MetricSpace Y] [Zero Y] {D : Canvas ι M Y}

/-- The rank-two joint and translation regrouping, on top of singleton data. -/
structure Full (D : Canvas ι M Y) : Prop where
  reg : D.Regular
  projective : D.Projective
  group (v w : M) {x y} (hx : x ≠ 0) (hy : y ≠ 0) {e f} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) :
    coneAdd (coneAdd (D.T v x) (D.minus e)) (coneAdd (D.T w y) (D.minus f)) =
      coneAdd (coneAdd (D.T v x) (D.T w y)) (coneAdd (D.minus e) (D.minus f))
  joint (v w : M) {x y} (hxy : LinearIndependent ℂ ![x,y]) :
    ∃ j, pairing j j = 2 ∧
      ∀ a b : ℂ, a • x + b • y ≠ 0 → 1 ≤ pairing (D.T (a • v + b • w) (a • x + b • y)) j

namespace Full

open Langlands

variable (h : D.Full) {e f : Vec ι}

include h

private lemma norm (v : M) {x} (hx : x ≠ 0) : pairing (D.T v x) (D.T v x) = 1 := by
  rw [h.reg.gram v hx hx _ (inner_self x)]
  field_simp

variable [CAT0Cone Y]

private lemma bound {v w : M} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (ho : ⟪e, f⟫_ℂ = 0)
    {t : ℝ} (ht : 0 < t) {j : Y} (hj : pairing j j = 2)
    (hx : 1 ≤ pairing (D.T v (t • e)) j) (hy : 1 ≤ pairing (D.T w (t • f)) j) :
    dist (coneAdd (D.r v e t) (D.r w f t)) (dilate t
      (coneAdd j (coneAdd (D.minus e) (D.minus f)))) ^ 2 ≤
      2 * pairing (D.r v e t) (D.r w f t) := by
  rw [h.reg.r_pair v w he hf ht ht, ho, norm_zero, zero_pow (by decide), mul_zero, zero_mul, add_zero]
  unfold r shift
  rw [← dilate_coneAdd _ _ ht.le, ← dilate_coneAdd _ _ ht.le, ← dilate_coneAdd _ _ ht.le,
    h.group v w (unit_scale_ne he ht) (unit_scale_ne hf ht) he hf, dist_dilate _ _ ht.le, mul_pow]
  let x := D.T v (t • e)
  let y := D.T w (t • f)
  have hp : 1 + 1 ≤ pairing (coneAdd x y) j :=
    (add_le_add hx hy).trans (pairing_coneAdd_ge ..)
  have hd : dist (coneAdd x y) j ^ 2 ≤ 2 * pairing x y := by
    have hx' : pairing x x = 1 := h.norm _ (unit_scale_ne he ht)
    have hy' : pairing y y = 1 := h.norm _ (unit_scale_ne hf ht)
    rw [dist_sq_eq, ← pairing_self, ← pairing_self, hj, pairing_coneAdd_self, hx', hy']
    linarith only [hp]
  let z := coneAdd (D.minus e) (D.minus f)
  have hz := dist_coneAdd_le (coneAdd x y) z j z
  rw [dist_self, add_zero] at hz
  refine le_trans (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ dist_nonneg hz 2).trans hd) (sq_nonneg t)) ?_
  change t ^ 2 * (2 * pairing x y) ≤ 2 * (t * t * pairing x y)
  exact le_of_eq (by ring)

omit [CAT0Cone Y] in
private lemma joint_t (v w : M) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (ho : ⟪e, f⟫_ℂ = 0)
    {t : ℝ} (ht : 0 < t) :
    ∃ j, pairing j j = 2 ∧ 1 ≤ pairing (D.T v (t • e)) j ∧
      1 ≤ pairing (D.T w (t • f)) j ∧
      ∀ a b : ℂ, ‖a • e + b • f‖ = 1 →
        1 ≤ pairing (D.T (a • v + b • w) (t • (a • e + b • f))) j := by
  have hx := unit_scale_ne he ht
  have hy := unit_scale_ne hf ht
  have li : LinearIndependent ℂ ![t • e,t • f] := by
    refine linearIndependent_fin2.mpr ⟨hy, ?_⟩
    intro a ha
    change a • (t • f) = t • e at ha
    apply hx
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    calc
      _ = ⟪t • e, a • (t • f)⟫_ℂ := by rw [ha]
      _ = _ := by rw [inner_smul_right, inner_scale_left, inner_scale_right, ho]; ring
  obtain ⟨j,hj,hp⟩ := h.joint v w li
  refine ⟨j,hj,?_,?_,fun a b hab => ?_⟩
  · simpa using hp 1 0 (by simpa using hx)
  · simpa using hp 0 1 (by simpa using hy)
  · have eq : t • (a • e + b • f) = a • (t • e) + b • (t • f) := by
      rw [smul_add, smul_comm t a, smul_comm t b]
    rw [eq]
    exact hp a b (eq ▸ unit_scale_ne hab ht)

variable [CompleteSpace Y]

private lemma nonneg (v w : M) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (ho : ⟪e, f⟫_ℂ = 0) :
    0 ≤ pairing (D.L v e) (D.L w f) := by
  apply ge_of_tendsto ((h.reg.tendsto v he).pairing (h.reg.tendsto w hf))
  filter_upwards [eventually_gt_atTop 0] with t ht
  obtain ⟨_,hj,hx,hy,-⟩ := h.joint_t v w he hf ho ht
  linarith only [(sq_nonneg _).trans (h.bound he hf ho ht hj hx hy)]

lemma orth (v w : M) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (ho : ⟪e, f⟫_ℂ = 0) :
    pairing (D.L v e) (D.L w f) = 0 := by
  have hp := pairing_coneAdd_ge (D.L v e) (D.L v (-e)) (D.L w f)
  rw [h.reg.opposite v he, zero_pairing] at hp
  have he' : ‖-e‖ = 1 := by rwa [norm_neg]
  linarith [h.nonneg v w he hf ho, h.nonneg v w he' hf (by simp [ho])]

private lemma err (v w : M) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (ho : ⟪e, f⟫_ℂ = 0) :
    Tendsto (fun t => √(2 * pairing (D.r v e t) (D.r w f t))) atTop (𝓝 0) := by
  have hlim := (((h.reg.tendsto v he).pairing (h.reg.tendsto w hf)).const_mul 2).sqrt
  rwa [h.orth v w he hf ho, mul_zero, Real.sqrt_zero] at hlim

omit [CompleteSpace Y] in
private lemma minus_combo (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (ho : ⟪e, f⟫_ℂ = 0)
    {g} (hg : ‖g‖ = 1) {a b : ℂ} (heq : g = a • e + b • f) :
    1 ≤ pairing (coneAdd (D.minus e) (D.minus f)) (D.minus g) := by
  have hae : ⟪e, g⟫_ℂ = a := by
    rw [heq, inner_add_right, inner_smul_right, inner_smul_right, ho, inner_self, he]
    simp
  have hbf : ⟪f, g⟫_ℂ = b := by
    rw [heq, inner_add_right, inner_smul_right, inner_smul_right,
      inner_eq_zero_symm.mp ho, inner_self, hf]
    simp
  have eq : ⟪a • e + b • f, g⟫_ℂ = 1 := by rw [← heq, inner_self, hg]; simp
  rw [inner_add_left, inner_smul_left, inner_smul_left, hae, hbf,
    Complex.conj_mul', Complex.conj_mul'] at eq
  refine le_trans ?_ (pairing_coneAdd_ge ..)
  rw [h.reg.trans.neg he hg, h.reg.trans.neg hf hg, hae, hbf]
  apply le_of_eq
  exact_mod_cast eq.symm

omit [CompleteSpace Y] in
private lemma minus_sq (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (ho : ⟪e, f⟫_ℂ = 0) :
    let z := coneAdd (D.minus e) (D.minus f)
    pairing z z = 2 := by
  dsimp only
  rw [pairing_coneAdd_self, h.reg.trans.neg he he, h.reg.trans.neg hf hf, h.reg.trans.neg he hf,
    ho, inner_self, inner_self, he, hf]
  norm_num

lemma rotate (v w : M) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (ho : ⟪e, f⟫_ℂ = 0)
    {a b c d : ℂ} {e' f'}
    (he' : ‖e'‖ = 1) (hf' : ‖f'‖ = 1) (ho' : ⟪e', f'⟫_ℂ = 0)
    (hx : e' = a • e + b • f) (hy : f' = c • e + d • f) :
    coneAdd (D.L v e) (D.L w f) =
      coneAdd (D.L (a • v + b • w) e') (D.L (c • v + d • w) f') := by
  have hm : coneAdd (D.minus e) (D.minus f) = coneAdd (D.minus e') (D.minus f') := by
    apply eq_of_gram
    rw [h.minus_sq he hf ho, h.minus_sq he' hf' ho', pairing_comm]
    have hx' := h.minus_combo he hf ho he' hx
    have hy' := h.minus_combo he hf ho hf' hy
    rw [pairing_comm] at hx' hy'
    linarith [pairing_coneAdd_ge (D.minus e') (D.minus f') (coneAdd (D.minus e) (D.minus f))]
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  rw [← add_zero (0 : ℝ)]
  refine le_of_tendsto_of_tendsto
    (((h.reg.tendsto v he).coneAdd (h.reg.tendsto w hf)).dist
      ((h.reg.tendsto _ he').coneAdd (h.reg.tendsto _ hf')))
    ((h.err v w he hf ho).add (h.err (a • v + b • w) (c • v + d • w) he' hf' ho')) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  obtain ⟨j,hj,h₁,h₂,hp⟩ := h.joint_t v w he hf ho ht
  subst e' f'
  have b1 := Real.le_sqrt_of_sq_le (h.bound he hf ho ht hj h₁ h₂)
  have b2 := Real.le_sqrt_of_sq_le (h.bound he' hf' ho' ht hj (hp a b he') (hp c d hf'))
  rw [hm] at b1
  rw [dist_comm] at b2
  exact le_trans (dist_triangle ..) (add_le_add b1 b2)

end Full
end Canvas
end OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity
