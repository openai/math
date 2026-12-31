module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity.Canvas.CanvasFoot
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity.PeelSetup

/-!
# Incidence estimates after calibration
-/

@[expose] public section

noncomputable section

open Filter
open scoped InnerProductSpace Topology
open OAI.Probability.Langlands.Cov

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity

open Probability.Langlands

open Canvas PeelGeo

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {X : Type} [MetricSpace X]

variable {p : X} {b : Bath ι p}
  {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M] (g : Graph b M)

lemma subline {r : ℕ} (d : Fin r → M) {y : Fin r → Vec ι}
    (hy : LinearIndependent ℂ y) (c : Fin r → ℂ)
    (v : M) {x} (hx : x ≠ 0) (hv : ∑ i, c i • d i = v) (he : ∑ i, c i • y i = x) :
    1 ≤ pairing (g.line v x) (g.ep d y) := by
  simpa only [Nat.cast_one, Graph.line] using g.nest (fun _ : Fin 1 => v)
    (x := fun _ => x) (linearIndependent_unique_iff.mpr hx) d hy (fun _ => ⟨c,hv,he⟩)

lemma line_scale (v : M) {x} (hx : x ≠ 0) {a : ℂ} (ha : a ≠ 0) :
    g.line (a • v) (a • x) = g.line v x := by
  have hax := smul_ne_zero ha hx
  have hp : 1 ≤ pairing (g.line (a • v) (a • x)) (g.line v x) := by
    unfold Graph.line
    exact subline g (fun _ : Fin 1 => v) (linearIndependent_unique_iff.mpr hx)
      (fun _ => a) _ hax (by simp) (by simp)
  apply eq_of_gram
  rw [pairing_self, pairing_self, line_sq g _ hax, line_sq g _ hx]
  linarith

lemma line_aux {x : Vec ι} (hx : x ≠ 0) :
    g.line 0 x = b.plus ((‖x‖ ^ 2)⁻¹ • Herm.square x) := by
  have hv := norm_pos_iff.mpr hx
  have hr := inv_pos.mpr hv
  have ha : ((‖x‖⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [← line_scale g 0 hx ha, smul_zero, Complex.coe_smul, Graph.line,
    g.aux (by rw [norm_smul, Real.norm_of_nonneg hr.le, inv_mul_cancel₀ hv.ne']),
    Herm.square_smul_real, inv_pow]

variable [PeelGeo] [CAT0 X] [CompleteSpace X]

lemma line_eval (hc : ∀ v, ‖v‖ = 1 → g.Calibrated v) (v : M) {x : Vec ι} (hx : x ≠ 0) (H) :
    (g.line v x).tpair (b.plus H) p = ⟪Herm.square x, H⟫_ℝ / (‖v‖ ^ 2 + ‖x‖ ^ 2) := by
  by_cases hv : v = 0
  · subst v
    rw [line_aux g hx, (geo b).plus, real_inner_smul_left]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    ring
  have hvp := norm_pos_iff.mpr hv
  have hr := inv_pos.mpr hvp
  have ha : ((‖v‖⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have huv : ‖((‖v‖⁻¹ : ℝ) : ℂ) • v‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le, inv_mul_cancel₀ hvp.ne']
  rw [← line_scale g v hx ha, hc _ huv (smul_ne_zero ha hx), Complex.coe_smul,
    Herm.square_smul_real, real_inner_smul_left, norm_smul, Real.norm_of_nonneg hr.le]
  field_simp

lemma plane_lower (v w : M) {x y} (hxy : LinearIndependent ℂ ![x,y])
    (a b' : ℂ) (h : a • x + b' • y ≠ 0) :
    1 ≤ (g.line (a • v + b' • w) (a • x + b' • y)).tpair (g.ep ![v,w] ![x,y]) p :=
  (subline g _ hxy ![a,b'] _ h (by simp [Fin.sum_univ_two]) (by simp [Fin.sum_univ_two])
    ).trans ((geo b).lower ..)

private lemma foot_axis (v : M) (hv : g.Calibrated v)
    {c f : Vec ι} (hc : c ≠ 0) (hf : ‖f‖ = 1) (ho : ⟪c, f⟫_ℂ = 0)
    {x : Vec ι} (hx : x ≠ 0) {t : ℝ} (he : x = c + t • f) :
    (1 + ‖c‖ ^ 2) / (1 + ‖x‖ ^ 2) ≤ (g.line v c).tpair (g.line v x) p := by
  have li : LinearIndependent ℂ ![c,f] := by
    refine linearIndependent_fin2.mpr ⟨unit_ne hf, fun a ha => hc ?_⟩
    change a • f = c at ha
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    calc
      _ = ⟪c, a • f⟫_ℂ := by rw [ha]
      _ = 0 := by rw [inner_smul_right, ho, mul_zero]
  let j := g.ep ![v,0] ![c,f]
  let z := b.plus (- Herm.square f)
  have jc : 1 ≤ j.tpair (g.line v c) p := by
    rw [(geo b).symm]
    simpa [j] using plane_lower g v 0 li 1 0 (by simpa using hc)
  have jf : 1 ≤ j.tpair (b.plus (Herm.square f)) p := by
    rw [(geo b).symm, ← g.aux hf]
    simpa [j, Graph.line] using plane_lower g v 0 li 0 1 (by simpa using unit_ne hf)
  have jx : 1 ≤ j.tpair (g.line v x) p := by
    rw [(geo b).symm, he]
    simpa [j] using plane_lower g v 0 li 1 t (by simpa [he] using hx)
  have z_eval (y) (hy : y ≠ 0) :
      z.tpair (g.line v y) p = - ‖⟪y, f⟫_ℂ‖ ^ 2 / (1 + ‖y‖ ^ 2) := by
    unfold z
    rw [(geo b).symm, hv hy, inner_neg_right, Herm.inner_square_square]
  have hj : dist j 0 ^ 2 = 2 := by unfold j; rw [g.sq _ li]; simp
  have hz : dist z 0 = 1 := by unfold z; rw [(geo b).speed, norm_neg, Herm.norm_square, hf, one_pow]
  have jz : j.tpair z p ≤ -1 := by
    unfold z
    linarith only [jf, plus_neg (b := b) j (Herm.square f)]
  have h := (geo b).sum_bound (g.line v c) j z (g.line v x) 0 (by
    rw [line_sq g v hc, hj, hz, z_eval c hc, ho, norm_zero, zero_pow (by decide),
      neg_zero, zero_div]
    linarith only [jc, jz])
  rw [Real.sqrt_zero, zero_mul, add_zero, z_eval x hx] at h
  refine le_trans ?_ ((add_le_add jx le_rfl).trans h)
  have n : ‖x‖ ^ 2 = ‖c‖ ^ 2 + t ^ 2 := by
    rw [he, norm_add_sq (𝕜 := ℂ), norm_smul, hf, mul_one, Real.norm_eq_abs, sq_abs,
      inner_scale_right, ho, mul_zero, map_zero, mul_zero, add_zero]
  have xf : ⟪x, f⟫_ℂ = t := by
    rw [he, inner_add_left, ho, zero_add, inner_scale_left, inner_self, hf]
    simp
  rw [xf, Complex.norm_real, Real.norm_eq_abs, sq_abs, n]
  field_simp
  linarith

lemma line_foot (v : M) (hv : g.Calibrated v)
    {c x : Vec ι} (hc : c ≠ 0) (h : ⟪c, x⟫_ℂ = ⟪c, c⟫_ℂ) :
    (1 + ‖c‖ ^ 2) / (1 + ‖x‖ ^ 2) ≤ (g.line v c).tpair (g.line v x) p := by
  by_cases he : x = c
  · subst x
    refine le_trans ?_ ((geo b).lower ..)
    rw [div_self (by positivity), pairing_self, line_sq g v hc]
  let t := ‖x - c‖
  have ht : 0 < t := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  refine foot_axis g v hv hc (f := t⁻¹ • (x-c)) ?_ ?_ (foot_ne hc h) (t := t) ?_
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ ht.ne']
  · rw [inner_scale_right, inner_sub_right, h, sub_self, mul_zero]
  · rw [smul_inv_smul₀ ht.ne']
    abel

end OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity
