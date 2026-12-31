module

public import OAI.NumberTheory.Langlands.LatticeModifications.SimplexBasic
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
Algebraic and differential lemmas on `simplexVol` and `simplexCall`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter Set
open scoped Topology

variable {ι : Type*} [Fintype ι] {z : ι → ℝ} {h : ℝ}

lemma vol_mono (hz : ∀ i, 0 < z i) : Monotone (simplexVol z) := by
  intro h H le
  rcases le_or_gt h 0 with hh | hh
  · rw [simplexVol_of_nonpos z hh]
    exact simplexVol_nonneg hz H
  rw [simplexVol_of_pos z hh, simplexVol_of_pos z (hh.trans_le le)]
  have := Finset.prod_pos (s := Finset.univ) fun i _ => hz i
  gcongr

lemma vol_scale (z : ι → ℝ) (h : ℝ) {r w : ℝ} (_hr : 0 < r) (hw : 0 < w) :
    simplexVol (r • z) (w * h) = (w / r)^Fintype.card ι * simplexVol z h := by
  rcases le_or_gt h 0 with hh | hh
  · rw [simplexVol_of_nonpos _ (mul_nonpos_of_nonneg_of_nonpos hw.le hh),
      simplexVol_of_nonpos z hh, mul_zero]
  rw [simplexVol_of_pos _ (mul_pos hw hh), simplexVol_of_pos z hh]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, mul_pow, div_eq_mul_inv, mul_inv_rev]
  ring

lemma vol_tendsto (hz : ∀ i, 0 < z i) (hh : 0 < h) :
    ContinuousAt (fun p => simplexVol p.1 p.2) (z, h) := by
  have hz' := (Finset.prod_pos (s := Finset.univ) fun i _ => hz i).ne'
  have : ContinuousAt (fun p : (ι → ℝ) × ℝ => p.2 ^ Fintype.card ι / (Fintype.card ι).factorial /
      ∏ i, p.1 i) (z, h) := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) hz'
  apply this.congr
  filter_upwards [(continuous_snd.tendsto (z,h)).eventually (lt_mem_nhds hh)]
  exact fun _ h => (simplexVol_of_pos _ h).symm

lemma call_free (z : ι → ℝ) (hh : h ≤ 0) : simplexCall z h = 0 := by
  simp [simplexCall, max_eq_right hh]

lemma call_of_nonneg (z : ι → ℝ) (hh : 0 ≤ h) :
    simplexCall z h =
      h^(Fintype.card ι+1) / (Fintype.card ι+1).factorial / ∏ i, z i := by
  simp [simplexCall, max_eq_left hh]

lemma call_pos (hz : ∀ i, 0 < z i) (hh : 0 < h) : 0 < simplexCall z h := by
  rw [call_of_nonneg _ hh.le]
  have := Finset.prod_pos (s := Finset.univ) fun i _ => hz i
  have := Nat.factorial_pos (Fintype.card ι+1)
  positivity

lemma call_nonneg (hz : ∀ i, 0 < z i) (h : ℝ) : 0 ≤ simplexCall z h := by
  rcases le_or_gt h 0 with hh | hh
  · exact (call_free _ hh).ge
  · exact (call_pos hz hh).le

lemma call_scale (z : ι → ℝ) (h : ℝ) {r w : ℝ} (_hr : 0 < r) (hw : 0 < w) :
    simplexCall (r • z) (w * h) = w * ((w / r)^Fintype.card ι * simplexCall z h) := by
  have R : max (w*h) 0 = w * max h 0 := by
    rcases le_total h 0 with q|q
    · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hw.le q), max_eq_right q, mul_zero]
    · rw [max_eq_left (mul_nonneg hw.le q), max_eq_left q]
  simp only [simplexCall, R, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, mul_pow, div_eq_mul_inv, mul_inv_rev]
  ring

lemma call_radial (z : ι → ℝ) (h : ℝ) {r : ℝ} (hr : 0 < r) :
    simplexCall (r • z) (r * h) = r * simplexCall z h := by
  rw [call_scale z h hr hr, div_self hr.ne', one_pow, one_mul]

lemma call_dilate (z : ι → ℝ) (h : ℝ) {r : ℝ} (hr : 0 < r) :
    simplexCall z (r * h) = r^(Fintype.card ι+1) * simplexCall z h := by
  simpa only [one_smul, div_one, pow_succ', mul_assoc] using call_scale z h one_pos hr

lemma call_cont (z : ι → ℝ) : Continuous (simplexCall z) := by
  unfold simplexCall
  fun_prop

lemma call_contAt (hz : ∀ i, 0 < z i) (h : ℝ) :
    ContinuousAt (fun p => simplexCall p.1 p.2) (z, h) := by
  unfold simplexCall
  exact ContinuousAt.div (by fun_prop) (by fun_prop) (Finset.prod_pos fun i _ => hz i).ne'

lemma call_deriv (z : ι → ℝ) (hh : 0 < h) :
    HasDerivAt (simplexCall z) (simplexVol z h) h := by
  have G := ((hasDerivAt_pow (Fintype.card ι + 1) h).div_const (↑(Fintype.card ι + 1).factorial)
    ).div_const (∏ i, z i)
  rw [show (↑(Fintype.card ι + 1 : ℕ) : ℝ) * h ^ (Fintype.card ι + 1 - 1) /
      ↑(Fintype.card ι + 1).factorial / ∏ i, z i = simplexVol z h by
    rw [simplexVol_of_pos z hh, Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel,
      mul_div_mul_left _ _ (by positivity)]] at G
  apply G.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hh] with x hx using call_of_nonneg z hx.le

lemma call_diff (hz : ∀ i, 0 < z i) (hh : 0 < h) :
    DifferentiableAt ℝ (fun p => simplexCall p.1 p.2) (z, h) := by
  have : DifferentiableAt ℝ (fun p : (ι → ℝ) × ℝ => p.2 ^ (Fintype.card ι + 1) / (Fintype.card ι+1).factorial /
      ∏ i, p.1 i) (z, h) := by
    simp only [div_eq_mul_inv]
    apply DifferentiableAt.mul (by fun_prop)
    classical
    have : DifferentiableAt ℝ ((fun z : ι → ℝ => ∏ i, z i) ∘ Prod.fst) (z, h) :=
      hasFDerivAt_finsetProd.differentiableAt.comp _ differentiableAt_fst
    exact this.inv (Finset.prod_pos fun i _ => hz i).ne'
  apply this.congr_of_eventuallyEq
  filter_upwards [(continuous_snd.tendsto (z,h)).eventually (lt_mem_nhds hh)] with p hp
  exact call_of_nonneg p.1 hp.le

lemma call_shift (hz : ∀ i, 0 < z i) (b : ℝ) :
    Tendsto (fun t => simplexCall z (t+b) / simplexCall z t) atTop (𝓝 1) := by
  have h0 : Tendsto (fun t => (1 + b/t)^(Fintype.card ι+1)) atTop (𝓝 1) := by
    simpa only [id_eq, add_zero, one_pow] using
      ((tendsto_const_nhds (x := (1:ℝ))).add ((tendsto_const_nhds (x := b)).div_atTop
        tendsto_id)).pow (Fintype.card ι+1)
  apply h0.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_gt_atTop (-b)] with t ht ht'
  have e : (1+b/t)*t = t+b := by field_simp
  rw [← e, call_dilate _ _ ((mul_pos_iff_of_pos_right ht).mp (by rw [e]; linarith)),
    mul_div_cancel_right₀ _ (call_pos hz ht).ne']

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent

/-!
Directional quotient limits.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℝ} {d : E →L[ℝ] ℝ} {p : E}
  {I : Type*} {l : Filter I} {x : I → E} {r : I → ℝ}

private lemma velocity {F : Filter (E × E)}
    (h : HasFDerivAtFilter f d F) (hr : ∀ᶠ i in l, 0 < r i) (v : E)
    (t : Tendsto (fun i => (x i + r i • v, x i)) l F) :
    Tendsto (fun i => (f (x i + r i • v) - f (x i)) / r i) l (𝓝 (d v)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := ε / (‖v‖+1)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [hr, t.eventually (h.isLittleO.def hd)] with i hi m
  simp only [add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg hi.le] at m
  rw [dist_eq_norm, div_sub' hi.ne', norm_div, Real.norm_of_nonneg hi.le,
    div_lt_iff₀ hi]
  refine lt_of_le_of_lt m ?_
  have e : δ * (‖v‖+1) = ε := div_mul_cancel₀ _ (by positivity)
  rw [← e]
  linarith [mul_pos hd hi]

lemma velocity_at (h : HasFDerivAt f d p) (t : Tendsto r l (𝓝 0))
    (hr : ∀ᶠ i in l, 0 < r i) (v : E) :
    Tendsto (fun i => (f (p + r i • v) - f p) / r i) l (𝓝 (d v)) := by
  apply velocity h hr v
  refine Tendsto.prodMk ?_ tendsto_const_pure
  simpa only [zero_smul, add_zero] using (t.smul (tendsto_const_nhds (x := v))).const_add p

lemma velocity_strict (h : HasStrictFDerivAt f d p) (tx : Tendsto x l (𝓝 p))
    (t : Tendsto r l (𝓝 0)) (hr : ∀ᶠ i in l, 0 < r i) (v : E) :
    Tendsto (fun i => (f (x i + r i • v) - f (x i)) / r i) l (𝓝 (d v)) := by
  apply velocity h hr v
  refine Tendsto.prodMk_nhds ?_ tx
  simpa only [zero_smul, add_zero] using tx.add (t.smul (tendsto_const_nhds (x := v)))

lemma fee_deriv {f : E × ℝ → ℝ} {d : E × ℝ →L[ℝ] ℝ} {b : ℝ}
    (h : HasFDerivAt f d (p,b)) :
    HasDerivAt (fun b => f (p,b)) (d (0,1)) b :=
  HasFDerivAt.comp_hasDerivAt b (f := fun h => (p,h)) h
    ((hasDerivAt_const b p).prodMk (hasDerivAt_id' b))

lemma call_strict {ι : Type*} [Fintype ι] {z : ι → ℝ} {b : ℝ} (hz : ∀ i, 0 < z i) (hb : 0 < b) :
    ∃ d : ((ι → ℝ) × ℝ) →L[ℝ] ℝ, HasStrictFDerivAt (fun p => simplexCall p.1 p.2) d (z,b) := by
  classical
  have s : ∃ d : ((ι → ℝ) × ℝ) →L[ℝ] ℝ,
      HasStrictFDerivAt ((fun z => ∏ i, z i) ∘ Prod.fst) d (z,b) :=
    ⟨_, hasStrictFDerivAt_finsetProd.comp (f := Prod.fst) _ hasStrictFDerivAt_fst⟩
  obtain ⟨d,h⟩ := s
  have hp := HasStrictFDerivAt.comp (z,b) (hasStrictFDerivAt_inv'
    (Finset.prod_pos (s := Finset.univ) fun i _ => hz i).ne') h
  have hs := ((hasStrictFDerivAt_snd.pow (Fintype.card ι + 1)).mul_const
    ((Fintype.card ι+1).factorial:ℝ)⁻¹).mul hp
  refine ⟨_, hs.congr_of_eventuallyEq ?_⟩
  filter_upwards [(continuous_snd.tendsto (z,b)).eventually (lt_mem_nhds hb)] with x hx
  simp [call_of_nonneg _ hx.le, div_eq_mul_inv]

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
