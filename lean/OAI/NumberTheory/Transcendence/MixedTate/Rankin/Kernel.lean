module

public import OAI.NumberTheory.Transcendence.MixedTate.Rankin.Defs
public import OAI.NumberTheory.Transcendence.MixedTate.Rankin.Domain
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable

/-! # The single-row primitive kernel -/

@[expose] public section
noncomputable section

open scoped ComplexConjugate MatrixGroups
open CongruenceSubgroup UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.MixedTate.Rankin

variable {m : ℕ}

def widthC (z : ℂ) : ℂ := z - conj z

lemma widthC_eq (z : ℂ) : widthC z = 2 * Complex.I * z.im := by
  apply Complex.ext <;> simp [widthC]
  ring

lemma norm_widthC (z : ℂ) : ‖widthC z‖ ≤ 2 * ‖z‖ :=
  (norm_sub_le _ _).trans (by simp [two_mul])

def seg (x : ℂ) (t : ℝ) : ℂ := t * x + (1 - t) * conj x

lemma seg_conj (x : ℂ) (t : ℝ) : conj (seg x t) = seg x (1 - t) := by
  simp [seg]; ring

lemma seg_affine (x : ℂ) (t a b : ℝ) :
    (a : ℂ) * seg x t + b = seg (a * x + b) t := by
  simp [seg]; ring

@[fun_prop] lemma continuous_seg (x : ℂ) : Continuous (seg x) := by
  unfold seg; fun_prop

lemma norm_seg_le (x : ℂ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖seg x t‖ ≤ ‖x‖ := by
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_of_nonneg ht.1, Complex.norm_of_nonneg (sub_nonneg.mpr ht.2),
    RCLike.norm_conj]
  exact le_of_eq (by ring)

lemma hasDerivAt_seg (x : ℂ) (t : ℝ) : HasDerivAt (seg x) (widthC x) t := by
  unfold seg
  simpa [widthC, sub_eq_add_neg] using!
    ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const x).add
      (((Complex.ofRealCLM.hasDerivAt (x := t)).const_sub 1).mul_const (conj x))

lemma integral_seg {F f : ℂ → ℂ} (hf : ∀ z, HasDerivAt F (f z) z)
    (hc : Continuous f) (x : ℂ) :
    widthC x * ∫ t : ℝ in (0:ℝ)..1, f (seg x t) = F x - F (conj x) := by
  rw [← intervalIntegral.integral_const_mul]
  have hd (t : ℝ) : HasDerivAt (F ∘ seg x) (widthC x * f (seg x t)) t :=
    (hf _).scomp t (hasDerivAt_seg x t)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [seg]

def kernelProd (z j : ℂ) (b : Bits m) (t : ℝ) : ℂ :=
  ∏ i, seg (v z (b i) / j) t

@[fun_prop] lemma continuous_kernelProd (z j : ℂ) (b : Bits m) :
    Continuous (kernelProd z j b) := by unfold kernelProd; fun_prop

def kernelInt (z j : ℂ) (b : Bits m) : ℂ :=
  ∫ t : ℝ in (0:ℝ)..1, kernelProd z j b t

lemma line_eq (z j : ℂ) (b : Bits m) :
    lineKernel z j b = widthC z / (j * conj j) * kernelInt z j b := rfl

lemma conj_int (z j : ℂ) (b : Bits m) :
    conj (kernelInt z j b) = kernelInt z j b := by
  unfold kernelInt
  rw [intervalIntegral.integral_of_le zero_le_one,
    ← integral_conj, ← intervalIntegral.integral_of_le zero_le_one]
  simp only [kernelProd, map_prod, seg_conj]
  rw [← intervalIntegral.integral_of_le zero_le_one]
  simpa only [sub_zero, sub_self] using!
    intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) (kernelProd z j b) 1

lemma conj_line (z j : ℂ) (b : Bits m) :
    conj (lineKernel z j b) = -lineKernel z j b := by
  rw [line_eq, map_mul, map_div₀, map_mul, conj_int]
  simp only [widthC, map_sub, RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

lemma norm_v_le (z : ℂ) (i : Fin 2) : ‖v z i‖ ≤ 1 + ‖z‖ := by
  fin_cases i <;> simp [v]

lemma norm_int_le (z j : ℂ) (b : Bits m) :
    ‖kernelInt z j b‖ ≤ ((1 + ‖z‖) / ‖j‖)^m := by
  have h (t : ℝ) (ht : t ∈ Set.uIoc 0 1) :
      ‖kernelProd z j b t‖ ≤ ((1 + ‖z‖) / ‖j‖)^m := by
    rw [Set.uIoc_of_le zero_le_one] at ht
    rw [kernelProd, norm_prod]
    conv_rhs => rw [← Finset.card_fin m]
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro i _
    apply (norm_seg_le _ ⟨ht.1.le,ht.2⟩).trans
    rw [norm_div]
    gcongr
    apply norm_v_le
  simpa [kernelInt] using! intervalIntegral.norm_integral_le_of_norm_le_const h

lemma tensor_int (z j : ℂ) (A : Fin m → Fin 2 → ℂ) :
    ∑ b : Bits m, (∏ i, A i (b i)) * kernelInt z j b =
      ∫ t : ℝ in (0:ℝ)..1, ∏ i, ∑ k, A i k * seg (v z k / j) t := by
  unfold kernelInt
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum]
  · refine intervalIntegral.integral_congr fun _ _ => ?_
    rw [Fintype.prod_sum]
    simp only [Finset.prod_mul_distrib, kernelProd]
  · intro b _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

def pairing (z : ℂ) (k : Fin 2) : ℂ :=
  if k = 0 then 1 else -conj z

lemma sum_pair (z j : ℂ) (t : ℝ) :
    ∑ k, pairing z k * seg (v z k / j) t = widthC z / j * (t : ℂ) := by
  simp [Fin.sum_univ_two, pairing, seg, v, widthC]
  ring

def contractedRow (m : ℕ) (z j : ℂ) : ℂ :=
  widthC z / (j * conj j) * ((widthC z / j)^m / ((m:ℂ)+1))

lemma contraction (z j : ℂ) :
    ∑ b : Bits m, (∏ i, pairing z (b i)) * lineKernel z j b =
      contractedRow m z j := by
  simp_rw [line_eq, mul_left_comm _ (widthC z / _)]
  rw [← Finset.mul_sum, tensor_int z j (fun _ => pairing z)]
  simp_rw [sum_pair, Finset.prod_const, Finset.card_fin, mul_pow]
  rw [intervalIntegral.integral_const_mul]
  have h : ∫ t : ℝ in (0:ℝ)..1, (t : ℂ)^m = 1 / ((m:ℂ)+1) := by
    simp_rw [← Complex.ofReal_pow]
    rw [intervalIntegral.integral_ofReal, integral_pow]
    simp
  rw [h]
  unfold contractedRow
  ring

section Slash

variable (γ : SL(2, ℤ)) (z : ℍ)

lemma width_smul :
    widthC ↑(γ • z) = widthC z / (denom γ z * conj (denom γ z)) := by
  rw [widthC_eq, widthC_eq, coe_im, ModularGroup.im_smul_eq_div_normSq,
    Complex.ofReal_div, Complex.mul_conj, mul_div_assoc, coe_im]

variable {j j' : ℂ} (hj : j * denom γ z = j')
include hj

lemma slash_base :
    widthC ↑(γ • z) / (j * conj j) = widthC z / (j' * conj j') := by
  rw [width_smul, ← hj, map_mul]
  ring

lemma slash_v (k : Fin 2) :
    v ↑(γ • z) k / j =
      γ k 0 * (v z 0 / j') + γ k 1 * (v z 1 / j') := by
  rw [← hj, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  have h : (γ k 0 : ℂ) * v z 0 + γ k 1 * v z 1 =
      v ↑(γ • z) k * denom γ z := by
    fin_cases k
    · simpa [v] using (sl_mul_denom γ z).symm
    · simp [v, ModularGroup.denom_apply]
  rw [h, mul_div_mul_right _ _ (denom_ne_zero _ _)]

lemma slash_line (b : Bits m) :
    lineKernel ↑(γ • z) j b =
      ∑ c : Bits m, (∏ i, (γ (b i) (c i) : ℂ)) * lineKernel z j' c := by
  simp_rw [line_eq, slash_base γ z hj, mul_left_comm _ (widthC ↑z / _)]
  rw [← Finset.mul_sum, tensor_int z j' (fun i k => γ (b i) k)]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  unfold kernelProd
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [slash_v γ z hj, Fin.sum_univ_two]
  simp only [seg, map_add, map_mul, map_intCast]
  ring

lemma slash_contracted :
    contractedRow m ↑(γ • z) j =
      contractedRow m z j' / conj (denom γ z)^m := by
  rw [contractedRow, contractedRow, slash_base γ z hj, width_smul]
  have h : widthC z / (denom γ z * conj (denom γ z)) / j =
      (widthC z / j') / conj (denom γ z) := by rw [← hj]; ring
  rw [h, div_pow (_ / j')]
  ring

end Slash

def imMul : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.compL ℝ ℂ ℂ ℂ
    (.id ℝ ℂ - Complex.conjCLE.toContinuousLinearMap)).comp
      (ContinuousLinearMap.mul ℝ ℂ)

lemma imMul_apply (x w : ℂ) : imMul x w = x * w - conj (x * w) := rfl

lemma hasFDerivAt_integral_seg (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hr : ∀ w, conj (f w) = f (conj w))
    {s : ℂ → ℂ} {s' z : ℂ} (hs : HasDerivAt s s' z) :
    HasFDerivAt (fun x => widthC (s x) * ∫ t : ℝ in (0:ℝ)..1, f (seg (s x) t))
      (imMul (f (s z) * s')) z := by
  obtain ⟨F,hF⟩ := hf.isExactOn_univ
  have h (w) : HasDerivAt F (f w) w := hF w (Set.mem_univ _)
  simp_rw [integral_seg h hf.continuous]
  have h1 := (h (s z)).hasFDerivAt.restrictScalars ℝ
  have h2 := ((h (conj (s z))).hasFDerivAt.restrictScalars ℝ).comp (s z)
    Complex.conjCLE.hasFDerivAt
  convert! (h1.sub h2).comp z (hs.hasFDerivAt.restrictScalars ℝ) using 1
  apply ContinuousLinearMap.ext
  intro w
  rw [imMul_apply]
  change _ = w * s' * f (s z) - conj (w * s') * f (conj (s z))
  rw [← hr]
  simp only [map_mul]
  ring

lemma hasFDerivAt_line (c d : ℝ) {j : ℂ → ℂ} (hj : ∀ z, j z = c * z + d)
    (z : ℂ) (hz : j z ≠ 0) (b : Bits m) :
    HasFDerivAt (fun x => lineKernel x (j x) b)
      (imMul (1 / j z ^ (m+2) * ∏ i, v z (b i))) z := by
  obtain ⟨a,e,hdet⟩ : ∃ a e : ℝ, (a:ℂ) * d - e * c = 1 := by
    by_cases hd : d = 0
    · have hc : (c:ℂ) ≠ 0 := fun hc => hz (by simp [hj, hc, hd])
      exact ⟨0, -c⁻¹, by push_cast; field_simp; ring⟩
    · exact ⟨d⁻¹, 0, by simp [hd]⟩
  let s (x : ℂ) := ((a:ℂ) * x + e) / j x
  have hs : HasDerivAt s (1 / j z ^ 2) z := by
    have lin (a e : ℂ) : HasDerivAt (fun x => a*x+e) a z := by
      simpa using! (((hasDerivAt_id' z).const_mul a).add_const e)
    have jd : HasDerivAt j c z := by rw [funext hj]; exact lin c d
    convert! (lin a e).div jd hz using 1
    rw [hj]
    congr 1
    linear_combination -hdet
  let L (k : Fin 2) (w : ℂ) : ℂ := if k = 0 then d*w - e else -(c:ℂ)*w + a
  let f (w : ℂ) := ∏ i, L (b i) w
  have hf : Differentiable ℂ f := by
    have hdiff (k) : Differentiable ℂ (L k) := by
      by_cases h : k = 0 <;> unfold L <;> simp only [h, ↓reduceIte] <;> fun_prop
    unfold f
    fun_prop
  have hr (w) : conj (f w) = f (conj w) := by simp [f,L,apply_ite]
  have hL (k) (x : ℂ) (hx : j x ≠ 0) :
      L k (s x) = v x k / j x := by
    unfold L v s
    split
    · field_simp
      rw [hj]
      linear_combination x * hdet
    · field_simp
      rw [hj]
      linear_combination hdet
  have hw (x : ℂ) (hx : j x ≠ 0) :
      widthC (s x) = widthC x / (j x * conj (j x)) := by
    have hx' : conj (j x) ≠ 0 := by simpa
    simp only [widthC,s,map_div₀,map_add,map_mul,Complex.conj_ofReal]
    field_simp
    simp only [hj,map_add,map_mul,Complex.conj_ofReal]
    linear_combination (x - conj x) * hdet
  have hseg (k) (w) (t) : L k (seg w t) = seg (L k w) t := by
    unfold L
    split <;> simp [seg] <;> ring
  have he : 1 / j z ^ (m+2) * (∏ i, v z (b i)) = f (s z) * (1 / j z ^ 2) := by
    simp only [f,hL _ z hz,Finset.prod_div_distrib,Finset.prod_const,Finset.card_fin,pow_add]
    ring
  rw [he]
  refine (hasFDerivAt_integral_seg f hf hr hs).congr_of_eventuallyEq ?_
  have hc : Continuous j := by rw [funext hj]; fun_prop
  filter_upwards [hc.continuousAt.eventually_ne hz] with x hx
  simp only [line_eq,hw x hx,f,hseg,hL _ x hx,kernelInt,kernelProd]

/-! ## Radial cutoff

We eventually choose t so that the support condition is
`δ M² |j|² / im z ≤ 1`. -/

inductive Part (m : ℕ)
| hol
| prim (b : Bits m)
| pair

def raw (k : Part m) (z j : ℂ) : ℂ :=
  match k with
  | .hol => 1 / j ^ (m+2)
  | .prim b => lineKernel z j b
  | .pair => contractedRow m z j

def radial (t x : ℝ) : ℝ := max (1 - t * x^2) 0

def cut (k : Part m) (t : ℝ) (z j : ℂ) : ℂ :=
  (radial t ‖j‖ : ℂ) ^ (m+1) * raw k z j

lemma cut_zero (k : Part m) (z j : ℂ) :
    cut k 0 z j = raw k z j := by simp [cut,radial]

lemma continuous_cut (k : Part m) (z j : ℂ) :
    Continuous (fun t => cut k t z j) := by unfold cut radial; fun_prop

lemma cut_eq_zero (k : Part m) {t : ℝ} {z j : ℂ} (h : 1 ≤ t * ‖j‖^2) :
    cut k t z j = 0 := by simp [cut, radial, max_eq_right (sub_nonpos.mpr h)]

lemma radial_nonneg (t x : ℝ) : 0 ≤ radial t x := le_max_right _ _

lemma norm_radial {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : ‖(radial t x : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_of_nonneg (radial_nonneg ..)]
  exact max_le (sub_le_self _ (by positivity)) zero_le_one

lemma radial_diff_one {a b t ρ : ℝ} (ht : 0 ≤ t)
    (ha : 0 < a) (hb : 0 < b) (hρ : b⁻¹ ≤ ρ) (hd : b - a ≤ 1) :
    radial t a - radial t b ≤ 2 * ρ := by
  have hr : 0 ≤ ρ := (inv_pos.mpr hb).le.trans hρ
  rcases le_total a b with hab|hab
  · have h : 1 - (a/b)^2 ≤ 2 * ρ := by
      have h' : 1 - a/b ≤ ρ := calc
        _ = (b-a)*b⁻¹ := by field_simp
        _ ≤ b⁻¹ := mul_le_of_le_one_left (by positivity) hd
        _ ≤ _ := hρ
      nlinarith [sq_nonneg (1-a/b)]
    rw [sub_le_iff_le_add]
    refine max_le ?_ (add_nonneg (by positivity) (radial_nonneg ..))
    calc
      _ = (1 - (a/b)^2) + (a/b)^2 * (1 - t*b^2) := by field_simp; ring
      _ ≤ _ := add_le_add h
        ((mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _)).trans
          (mul_le_of_le_one_left (radial_nonneg ..)
            (pow_le_one₀ (by positivity) ((div_le_one hb).mpr hab))))
  · have : radial t a ≤ radial t b := by unfold radial; gcongr
    linarith

section

variable {z j j' : ℂ} {H ρ t : ℝ}

lemma norm_raw (k : Part m) (hH : 1 + 2 * ‖z‖ ≤ H) (hρ : ‖j‖⁻¹ ≤ ρ) :
    ‖raw k z j‖ ≤ H^(m+1) * ρ^(m+2) := by
  have hn := norm_nonneg z
  have h1 : 1 ≤ H := by linarith
  have h0 := zero_le_one.trans h1
  have hr : 0 ≤ ρ := (inv_nonneg.mpr (norm_nonneg _)).trans hρ
  have hw := (norm_widthC z).trans (show _ ≤ H by linarith)
  have hw' : ‖widthC z / (j * conj j)‖ ≤ H * ρ^2 := by
    rw [norm_div, norm_mul, RCLike.norm_conj, div_eq_mul_inv, mul_inv, sq]
    gcongr
  have he : H * ρ^2 * (H*ρ)^m = H^(m+1) * ρ^(m+2) := by ring
  cases k with
  | hol =>
    rw [raw, one_div, norm_inv, norm_pow, ← inv_pow]
    exact (pow_le_pow_left₀ (by positivity) hρ _).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1))
  | prim b =>
    rw [raw,line_eq,norm_mul,← he]
    refine mul_le_mul hw' ((norm_int_le z j b).trans ?_) (norm_nonneg _) (by positivity)
    rw [div_eq_mul_inv]
    gcongr
    linarith
  | pair =>
    rw [raw,contractedRow,norm_mul,← he]
    refine mul_le_mul hw' ?_ (norm_nonneg _) (by positivity)
    rw [norm_div,norm_pow,norm_div, ← Nat.cast_add_one, Complex.norm_natCast]
    refine (div_le_self (by positivity) (by simp)).trans ?_
    rw [div_eq_mul_inv]
    gcongr

lemma norm_cut (k : Part m) (ht : 0 ≤ t) (hH : 1 + 2 * ‖z‖ ≤ H) (hρ : ‖j‖⁻¹ ≤ ρ) :
    ‖cut k t z j‖ ≤ H^(m+1) * ρ^(m+2) := by
  rw [cut,norm_mul,norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (norm_radial ht _))).trans
    (norm_raw k hH hρ)

private lemma norm_mul_sub_mul {x y x' y' : ℂ} {X Y A B : ℝ}
    (hx : ‖x‖ ≤ X) (hy : ‖y'‖ ≤ Y) (dx : ‖x-x'‖ ≤ A) (dy : ‖y-y'‖ ≤ B) :
    ‖x*y - x'*y'‖ ≤ X*B + A*Y := by
  rw [show x*y-x'*y' = x*(y-y') + (x-x')*y' by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul hx dy (norm_nonneg _) ((norm_nonneg _).trans hx))
    (mul_le_mul dx hy (norm_nonneg _) ((norm_nonneg _).trans dx))

lemma norm_raw_diff (k : Part 0) (hH : 1 + 2 * ‖z‖ ≤ H)
    (hj : j ≠ 0) (hj' : j' ≠ 0) (hρ : ‖j‖⁻¹ ≤ ρ) (hρ' : ‖j'‖⁻¹ ≤ ρ)
    (hd : ‖j-j'‖ ≤ 1) :
    ‖raw k z j - raw k z j'‖ ≤ 2 * H * ρ^3 := by
  rw [← norm_inv] at hρ hρ'
  have hr := (norm_nonneg _).trans hρ
  have h1 : 1 ≤ H := by linarith [norm_nonneg z]
  have hx : ‖j⁻¹ - j'⁻¹‖ ≤ ρ^2 := by
    rw [show j⁻¹ - j'⁻¹ = -(j-j') * (j⁻¹*j'⁻¹) by field_simp; ring,
      norm_mul,norm_neg,norm_mul,sq]
    apply (mul_le_of_le_one_left (by positivity) hd).trans
    gcongr
  have hw : ‖widthC z / (j * conj j) - widthC z / (j' * conj j')‖ ≤ 2 * H * ρ^3 := by
    simp only [div_eq_mul_inv, mul_inv, ← map_inv₀, ← mul_sub, norm_mul]
    have hp := norm_mul_sub_mul hρ ((RCLike.norm_conj j'⁻¹).trans_le hρ') hx
      (show ‖conj j⁻¹ - conj j'⁻¹‖ ≤ ρ^2 by rwa [← map_sub, RCLike.norm_conj])
    rw [show 2*H*ρ^3 = H*(ρ*ρ^2 + ρ^2*ρ) by ring]
    exact mul_le_mul ((norm_widthC z).trans (by linarith)) hp (norm_nonneg _) (zero_le_one.trans h1)
  cases k with
  | hol =>
    simp only [raw, one_div, mul_inv, zero_add, sq]
    apply (norm_mul_sub_mul hρ hρ' hx hx).trans
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (pow_nonneg hr 3)]
  | prim b =>
    simpa [raw,line_eq,kernelInt,kernelProd] using hw
  | pair =>
    simpa [raw,contractedRow] using hw

lemma norm_cut_diff (k : Part 0) (ht : 0 ≤ t) (hH : 1 + 2 * ‖z‖ ≤ H)
    (hj : j ≠ 0) (hj' : j' ≠ 0) (hρ : ‖j‖⁻¹ ≤ ρ) (hρ' : ‖j'‖⁻¹ ≤ ρ)
    (hd : ‖j-j'‖ ≤ 1) :
    ‖cut k t z j - cut k t z j'‖ ≤ 4 * H * ρ^3 := by
  have ha := norm_pos_iff.mpr hj
  have hb := norm_pos_iff.mpr hj'
  have hc : ‖(radial t ‖j‖ : ℂ) - radial t ‖j'‖‖ ≤ 2 * ρ := by
    obtain ⟨h,h'⟩ := abs_sub_le_iff.mp ((abs_norm_sub_norm_le j j').trans hd)
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_le_iff]
    exact ⟨radial_diff_one ht ha hb hρ' h', radial_diff_one ht hb ha hρ h⟩
  simp only [cut,zero_add,pow_one]
  apply (norm_mul_sub_mul (norm_radial ht _) (norm_raw k hH hρ') hc
    (norm_raw_diff k hH hj hj' hρ hρ' hd)).trans
  exact le_of_eq (by ring)

end

def size (z : ℂ) : ℝ := 1 + ‖z‖ + z.im⁻¹

lemma size_ge {z : ℂ} (hz : 0 < z.im) :
    1 ≤ size z ∧ ‖z‖ ≤ size z ∧ z.im⁻¹ ≤ size z := by
  unfold size
  have := norm_nonneg z
  have := inv_pos.mpr hz
  constructor
  · linarith
  constructor <;> linarith

lemma continuousAt_size {z : ℂ} (hz : 0 < z.im) : ContinuousAt size z := by
  unfold size
  fun_prop (disch := exact hz.ne')

open EisensteinSeries in
private lemma r_inv_le (z : ℍ) : (r z)⁻¹ ≤ size z ^ 2 := by
  obtain ⟨h,h₁,h₂⟩ := size_ge z.2
  have hq : z.re ^ 2 + z.im ^ 2 = ‖(z:ℂ)‖^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, coe_im, coe_re, sq, sq]
  rw [r]
  rcases min_choice z.im (Real.sqrt (r1 z)) with hm|hm
  · rw [hm]
    exact h₂.trans (le_self_pow₀ h (by decide))
  · rw [hm, r1, hq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq z.im_pos.le,
      Real.sqrt_sq (norm_nonneg _), inv_div, div_eq_mul_inv, sq]
    exact mul_le_mul h₁ h₂ (by positivity) (zero_le_one.trans h)

abbrev Row := Fin 2 → ℤ
abbrev Index := ℤ × ℤ

variable {M : ℕ}

def row (r : ZMod M) (p : Index) : Row :=
  ![(M:ℤ)*p.1, (M:ℤ)*p.2 + r.val]

lemma row_injective [NeZero M] (r : ZMod M) : Function.Injective (row r) := by
  have mne : (M:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne M
  intro p q h
  exact Prod.ext (mul_left_cancel₀ mne (congrFun h 0))
    (mul_left_cancel₀ mne (add_right_cancel (congrFun h 1)))

def residue (r : ZMod M) (q : Row) : Prop :=
  (q 0 : ZMod M) = 0 ∧ (q 1 : ZMod M) = r

lemma residue_row [NeZero M] (r : ZMod M) (p : Index) : residue r (row r p) := by
  simp [row,residue]

lemma residue_iff [NeZero M] (r : ZMod M) (q : Row) : residue r q ↔ ∃ p, row r p = q := by
  constructor
  · rintro ⟨h,h'⟩
    obtain ⟨x,hx⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
    obtain ⟨y,hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (q 1 - r.val) M).mp (by simp [h'])
    refine ⟨(x,y), ?_⟩
    funext i
    fin_cases i
    · exact hx.symm
    · exact (sub_eq_iff_eq_add.mp hy).symm
  · rintro ⟨p,rfl⟩
    exact residue_row ..

lemma lat_row [NeZero M] (r : ZMod M) (z : ℂ) (p : Index) :
    lat r z p = (row r p 0 * z + row r p 1) / M := by
  simp [lat,row]
  have : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  field_simp
  ring

def tailW (r : ZMod M) (p : Index) : ℝ := ‖row r p‖⁻¹

def env (M : ℕ) (z : ℂ) : ℝ := (M + 3) * size z ^ 2

lemma env_ge (M : ℕ) {z : ℂ} (hz : 0 < z.im) : 1 + 2 * ‖z‖ ≤ env M z := by
  obtain ⟨h,h',_⟩ := size_ge hz
  unfold env
  have hs := le_self_pow₀ h (by decide : 2 ≠ (0:ℕ))
  nlinarith [show 0 ≤ M * size z ^ 2 by positivity]

lemma one_le_env (M : ℕ) {z : ℂ} (hz : 0 < z.im) : 1 ≤ env M z :=
  (le_add_of_nonneg_right (by positivity)).trans (env_ge M hz)

lemma tail_nonneg (r : ZMod M) (p : Index) : 0 ≤ tailW r p := by
  unfold tailW; positivity

variable [NeZero M]

lemma tail_sum (r : ZMod M) : Summable (fun p => (tailW r p)^3) := by
  have h := (EisensteinSeries.summable_one_div_norm_rpow (by norm_num : (2:ℝ) < 3)).comp_injective
    (row_injective r)
  simpa [Function.comp_def,tailW, Real.rpow_neg (norm_nonneg _),inv_pow] using h

open EisensteinSeries in
omit [NeZero M] in
lemma tail_le (r : ZMod M) (p : Index) : tailW r p ≤ 1 := by
  rcases eq_or_ne (row r p) 0 with h|h
  · simp [tailW,h]
  apply inv_le_one_of_one_le₀
  have hn := norm_pos_iff.mpr h
  rw [norm_eq_max_natAbs] at hn ⊢
  exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hn)

lemma lat_bound {r : ZMod M} (hr : r ≠ 0) (p : Index) {z : ℂ} (hz : 0 < z.im) :
    lat r z p ≠ 0 ∧ ‖lat r z p‖⁻¹ ≤ env M z * tailW r p := by
  have hn : row r p ≠ 0 := by
    intro he
    apply hr
    rw [← (residue_row r p).2,he]
    simp
  let z' : ℍ := ⟨z,hz⟩
  have h : EisensteinSeries.r z' * ‖row r p‖ / M ≤ ‖lat r z p‖ := by
    rw [lat_row, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (EisensteinSeries.r_mul_max_le z' hn) (Nat.cast_nonneg _)
  have hp := EisensteinSeries.r_pos z'
  have hn' := norm_pos_iff.mpr hn
  have hp' : 0 < EisensteinSeries.r z' * ‖row r p‖ / M := div_pos (by positivity)
    (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M))
  refine ⟨norm_pos_iff.mp (hp'.trans_le h), ?_⟩
  rw [← one_div]
  refine (one_div_le_one_div_of_le hp' h).trans ?_
  rw [one_div_div, div_eq_mul_inv, mul_inv, ← mul_assoc, env, tailW]
  have hi : (EisensteinSeries.r z')⁻¹ ≤ size z^2 := r_inv_le z'
  gcongr
  linarith

lemma lat_diff (r s : ZMod M) (p : Index) (z : ℂ) :
    ‖lat r z p - lat s z p‖ ≤ 1 := by
  simp only [lat,add_sub_add_left_eq_sub, ← sub_div,norm_div,Complex.norm_natCast]
  rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M))]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_sub_le_iff]
  constructor
  · exact (sub_le_self _ (Nat.cast_nonneg _)).trans (by exact_mod_cast (ZMod.val_lt r).le)
  · exact (sub_le_self _ (Nat.cast_nonneg _)).trans (by exact_mod_cast (ZMod.val_lt s).le)

def cutLat (k : Part m) (t : ℝ) (r : ZMod M) (z : ℂ) (p : Index) : ℂ :=
  cut k t z (lat r z p)

lemma cutLat_pos_degree (k : Part m) (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t)
    {r : ZMod M} (hr : r ≠ 0) {z : ℂ} (hz : 0 < z.im) (p : Index) :
    ‖cutLat k t r z p‖ ≤ env M z ^ (2*m+4) * tailW r p ^ 3 := by
  refine (norm_cut k ht (env_ge M hz) (lat_bound hr p hz).2).trans ?_
  rw [mul_pow, ← mul_assoc, ← pow_add]
  exact mul_le_mul (pow_le_pow_right₀ (one_le_env M hz) (by omega))
    (pow_le_pow_of_le_one (tail_nonneg ..) (tail_le ..) (by omega))
    (pow_nonneg (tail_nonneg ..) _) (pow_nonneg (zero_le_one.trans (one_le_env M hz)) _)

lemma cutLat_bound (k : Part m) {t : ℝ} (ht : 0 < t)
    {r : ZMod M} (hr : r ≠ 0) {z : ℂ} (hz : 0 < z.im) (p : Index) :
    ‖cutLat k t r z p‖ ≤ (1 + t⁻¹) * env M z ^ (2*m+4) * tailW r p ^ 3 := by
  have hH := zero_le_one.trans (one_le_env M hz)
  have hw := tail_nonneg r p
  obtain hm|hm := eq_or_ne m 0
  swap
  · rw [mul_assoc]
    exact (cutLat_pos_degree k (Nat.pos_of_ne_zero hm) ht.le hr hz p).trans
      (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity)))
  subst m
  obtain hs|hs := le_total 1 (t * ‖lat r z p‖^2)
  · rw [cutLat, cut_eq_zero _ hs, norm_zero]
    positivity
  have h := lat_bound hr p hz
  have hsq : ‖lat r z p‖^2 ≤ t⁻¹ := by rwa [← one_div, le_div_iff₀' ht]
  have h1 : 1 ≤ (1 + t⁻¹) * (env M z * tailW r p) := calc
    _ = ‖lat r z p‖ * ‖lat r z p‖⁻¹ := (mul_inv_cancel₀ (norm_ne_zero_iff.mpr h.1)).symm
    _ ≤ _ := mul_le_mul (by nlinarith) h.2 (by positivity) (by positivity)
  refine (norm_cut k ht.le (env_ge M hz) h.2).trans ?_
  apply (le_mul_of_one_le_left (by positivity) h1).trans
  exact le_of_eq (by ring)

lemma cutLat_diff (k : Part m) {t : ℝ} (ht : 0 ≤ t)
    {r s : ZMod M} (hr : r ≠ 0) (hs : s ≠ 0) {z : ℂ} (hz : 0 < z.im) (p : Index) :
    ‖cutLat k t r z p - cutLat k t s z p‖ ≤
      4 * env M z ^ (2*m+4) * (tailW r p ^ 3 + tailW s p ^ 3) := by
  have hH := zero_le_one.trans (one_le_env M hz)
  have hw := tail_nonneg r p
  have hw' := tail_nonneg s p
  obtain hm|hm := Nat.eq_zero_or_pos m
  swap
  · apply ((norm_sub_le _ _).trans (add_le_add (cutLat_pos_degree k hm ht hr hz p)
      (cutLat_pos_degree k hm ht hs hz p))).trans
    rw [← mul_add, mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  subst m
  have hj := lat_bound hr p hz
  have hj' := lat_bound hs p hz
  let u := max (tailW r p) (tailW s p)
  refine (norm_cut_diff k ht (env_ge M hz) hj.1 hj'.1 (ρ := env M z * u)
    (hj.2.trans (mul_le_mul_of_nonneg_left (le_max_left ..) hH))
    (hj'.2.trans (mul_le_mul_of_nonneg_left (le_max_right ..) hH))
    (lat_diff ..)).trans ?_
  have hu : u^3 ≤ tailW r p ^ 3 + tailW s p ^ 3 := by
    unfold u
    rcases max_choice (tailW r p) (tailW s p) with h|h <;> rw [h]
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_left (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (by positivity))
  exact le_of_eq (by ring)

end OAI.NumberTheory.Transcendence.MixedTate.Rankin
