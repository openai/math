module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.CriticalAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Critical exit lengths
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix Set Filter Topology
open scoped Analysis.Langlands.Frobenius BlockNorm ComplexOrder

variable {n : ℕ} {ι κ τ : Type} {A : StarSubalgebra ℝ (Mat n)}

variable {a : ℝ} {V : Volume n} {D E : Sq n ι} {x y : ι → Mat n}


section

variable [DecidableEq ι]

lemma interpolate_eq (D : Sq n ι) (t : ℝ) : interpolate D t = 1 + t • (D - 1) := by
  unfold interpolate
  congr!

@[simp] lemma interpolate_zero (D : Sq n ι) : interpolate D 0 = 1 := by simp [interpolate_eq]

end

@[simp] lemma interpolate_one (D : Sq n ι) : interpolate D 1 = D := by classical simp [interpolate_eq]

lemma Pos.interpolate (h : Pos D) {t : ℝ} (ht : t ∈ Icc 0 1) : Pos (interpolate D t) := by
  classical
  rcases eq_or_lt_of_le ht.1 with h0|h0
  · rw [← h0,interpolate_zero]
    exact Pos.one
  rw [interpolate_eq, smul_sub, add_sub_left_comm, ← one_smul ℝ (1 : Sq n ι)]
  exact (h.smul h0).add (by
    simpa [sub_smul] using Pos.one.psd.smul (sub_nonneg.mpr ht.2))

lemma Herm.interpolate (h : Herm A D) (t : ℝ) : Herm A (interpolate D t) := by
  classical
  rw [interpolate_eq]
  exact Herm.one.add ((h.sub Herm.one).smul t)

lemma continuous_interpolate :
    Continuous (fun p : Sq n ι × ℝ => interpolate p.1 p.2) := by
  classical
  simp_rw [interpolate_eq]
  exact continuous_const.add (continuous_snd.smul (continuous_fst.sub continuous_const))

variable [Fintype ι] [DecidableEq ι]

lemma hasDerivAt_interpolate (D : Sq n ι) (t : ℝ) :
    HasDerivAt (interpolate D) (D - 1) t := by
  rw [show interpolate D = _ from funext (interpolate_eq D)]
  simpa using ((hasDerivAt_id' t).smul_const (D - 1)).const_add (1 : Sq n ι)

def rate (a : ℝ) (D : Sq n ι) (t : ℝ) :=
  a * tr ((D-1) * inverse (interpolate D t))

lemma hasDerivAt_factor_interpolate (h : Pos D) (a : ℝ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    HasDerivAt (fun t => factor a (interpolate D t))
      (rate a D t * factor a (interpolate D t)) t :=
  hasDerivAt_factor (h.interpolate ht) (hasDerivAt_interpolate _ _) a

lemma hasDerivAt_log_factor_interpolate (h : Pos D) (a : ℝ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    HasDerivAt (fun t => Real.log (factor a (interpolate D t))) (rate a D t) t := by
  have h0 := ((h.interpolate ht).factor_pos a).ne'
  simpa only [mul_div_cancel_right₀ _ h0] using (hasDerivAt_factor_interpolate h a ht).log h0

lemma rate_mono (ha : 0 ≤ a) (hd : Pos D) (h : PSD (E-D)) {t : ℝ} (ht : t ∈ Icc 0 1) :
    rate a D t ≤ rate a E t := by
  unfold rate
  refine mul_le_mul_of_nonneg_left ?_ ha
  rcases eq_or_lt_of_le ht.1 with h0|h0
  · rw [← h0, interpolate_zero, interpolate_zero, inverse_one, mul_one, mul_one,
      ← sub_nonneg, ← tr_sub, sub_sub_sub_cancel_right]
    exact h.tr_nonneg
  have hh : PSD (interpolate E t - interpolate D t) := by
    rw [interpolate_eq, interpolate_eq, add_sub_add_left_eq_sub, ← smul_sub,
      sub_sub_sub_cancel_right]
    exact h.smul h0.le
  have aux (D : Sq n ι) (hd : Pos D) :
      t • ((D-1)*inverse (interpolate D t)) = 1-inverse (interpolate D t) := by
    have he : t • (D-1) = interpolate D t - 1 := by simp [interpolate_eq]
    rw [← smul_mul_assoc, he, sub_mul, (hd.interpolate ht).mul_inverse, one_mul]
  have he : Pos E := by simpa using hd.add h
  apply (mul_le_mul_iff_right₀ h0).mp
  rw [← tr_smul, ← tr_smul, aux _ hd, aux _ he, ← sub_nonneg, ← tr_sub,
    sub_sub_sub_cancel_left]
  exact (inverse_anti (hd.interpolate ht) hh).tr_nonneg

lemma factor_ratio_mono (ha : 0 ≤ a) (hd : Pos D) (h : PSD (E-D))
    {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) (hst : s ≤ t) :
    factor a (interpolate D t) / factor a (interpolate D s) ≤
      factor a (interpolate E t) / factor a (interpolate E s) := by
  have he : Pos E := by simpa using hd.add h
  let f (D : Sq n ι) (t : ℝ) := Real.log (factor a (interpolate D t))
  have df (u : ℝ) (hu : u ∈ Icc 0 1) :
      HasDerivAt (fun u => f E u - f D u) (rate a E u - rate a D u) u :=
    (hasDerivAt_log_factor_interpolate he a hu).sub (hasDerivAt_log_factor_interpolate hd a hu)
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
    (fun u hu => (df u hu).continuousAt.continuousWithinAt)
    (fun u hu => (df u (interior_subset hu)).hasDerivWithinAt)
    (fun u hu => sub_nonneg.mpr (rate_mono ha hd h (interior_subset hu))) hs ht hst
  have hs' := (hd.interpolate hs).factor_pos a
  have hs'' := (he.interpolate hs).factor_pos a
  have ht' := (hd.interpolate ht).factor_pos a
  have ht'' := (he.interpolate ht).factor_pos a
  rw [← Real.log_le_log_iff (div_pos ht' hs') (div_pos ht'' hs''),
    Real.log_div ht'.ne' hs'.ne', Real.log_div ht''.ne' hs''.ne']
  unfold f at hm
  linarith

variable {r r' : Sq n Unit} {N j : ℕ}

lemma frac_mem (h : j ≤ N) : (j : ℝ) / N ∈ Icc (0 : ℝ) 1 := by
  constructor
  · positivity
  · exact div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)

lemma exitLength_pos (hr : Pos r) (a : ℝ) (hj : j < N) : 0 < exitLength a r N j :=
  div_pos ((hr.interpolate (frac_mem hj)).factor_pos a)
    ((hr.interpolate (frac_mem hj.le)).factor_pos a)

lemma exitLength_mono (ha : 0 ≤ a) (hr : Pos r) (h : PSD (r'-r)) (hj : j < N) :
    exitLength a r N j ≤ exitLength a r' N j :=
  factor_ratio_mono ha hr h (frac_mem hj.le) (frac_mem hj)
    (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) (by positivity))

@[simp] lemma exitLength_one (a : ℝ) (N j : ℕ) :
    exitLength a (1 : Sq n Unit) N j = 1 := by
  simp [exitLength, interpolate_eq]

lemma prod_exitLength_range (hr : Pos r) (a : ℝ) {m : ℕ} (hm : m ≤ N) :
    ∏ j ∈ Finset.range m, exitLength a r N j =
       factor a (interpolate r ((m : ℝ) / N)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' : m ≤ N := (Nat.le_succ m).trans hm
    rw [Finset.prod_range_succ, ih hm', exitLength]
    exact mul_div_cancel₀ _ (((hr.interpolate (frac_mem hm')).factor_pos a).ne')

lemma prod_exitLength (hr : Pos r) (a : ℝ) (hN : 0 < N) :
    ∏ j : Fin N, exitLength a r N j = factor a r := by
  rw [Fin.prod_univ_eq_prod_range, prod_exitLength_range hr a le_rfl,
    div_self (by positivity), interpolate_one]

def secant (a : ℝ) (D : Sq n ι) (s t : ℝ) :=
  rate a D t * factor a (interpolate D t) / factor a (interpolate D s)

lemma secant_self (h : Pos D) (a : ℝ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    secant a D t t = rate a D t :=
  mul_div_cancel_right₀ _ ((h.interpolate ht).factor_pos a).ne'

lemma exitLength_eq (hr : Pos r) (a : ℝ) (hj : j < N) :
    ∃ t ∈ Ioo ((j : ℝ) / N) (((j+1 : ℕ) : ℝ) / N),
      N * (exitLength a r N j - 1) = secant a r ((j : ℝ) / N) t := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt hj
  let s := (j : ℝ) / N
  let u := ((j+1 : ℕ) : ℝ) / N
  have e : u-s = (N : ℝ)⁻¹ := by simp [s,u,add_div]
  have hsu : s < u := sub_pos.mp (e.symm ▸ inv_pos.mpr hN)
  have hsub : Icc s u ⊆ Icc 0 1 := Icc_subset_Icc (frac_mem hj.le).1 (frac_mem hj).2
  obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope _ _ hsu
    (fun t ht => (hasDerivAt_factor_interpolate hr a (hsub ht)).continuousAt.continuousWithinAt)
    (fun t ht => hasDerivAt_factor_interpolate hr a (hsub (Ioo_subset_Icc_self ht)))
  refine ⟨t,ht,?_⟩
  rw [exitLength, secant, ht', e, div_inv_eq_mul, sub_mul]
  have hs := (hr.interpolate (frac_mem hj.le)).factor_pos a
  unfold s u
  field_simp

lemma continuousAt_secant (a : ℝ) (h : Pos D) {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    ContinuousAt (fun p : Sq n ι × ℝ × ℝ => secant a p.1 p.2.1 p.2.2) (D,s,t) := by
  have h₁ : Continuous (fun p : Sq n ι × ℝ × ℝ => interpolate p.1 p.2.1) :=
    continuous_interpolate.comp (continuous_fst.prodMk continuous_snd.fst)
  have h₂ : Continuous (fun p : Sq n ι × ℝ × ℝ => interpolate p.1 p.2.2) :=
    continuous_interpolate.comp (continuous_fst.prodMk continuous_snd.snd)
  unfold secant rate
  refine ContinuousAt.div (ContinuousAt.mul (continuousAt_const.mul ?_)
    ((continuousAt_factor (h.interpolate ht) a).comp_of_eq h₂.continuousAt rfl))
    ((continuousAt_factor (h.interpolate hs) a).comp_of_eq h₁.continuousAt rfl)
    ((h.interpolate hs).factor_pos a).ne'
  exact continuous_tr.continuousAt.comp ((continuousAt_fst.sub continuousAt_const).mul
    ((continuousAt_inverse (h.interpolate ht)).comp_of_eq h₂.continuousAt rfl))

lemma exitLength_bound (a : ℝ) {K : Set (Sq n Unit)}
    (hK : IsCompact K) (hp : ∀ r ∈ K, Pos r) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ∈ K, ∀ N j : ℕ, j < N → |exitLength a r N j - 1| ≤ C / N := by
  have hc : ContinuousOn (fun p : Sq n Unit × ℝ × ℝ => secant a p.1 p.2.1 p.2.2)
      (K ×ˢ (Icc 0 1 ×ˢ Icc 0 1)) := by
    rintro ⟨r,s,t⟩ ⟨hr,hs,ht⟩
    exact (continuousAt_secant a (hp r hr) hs ht).continuousWithinAt
  obtain ⟨C,hC⟩ := (hK.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn hc
  refine ⟨max 1 C, by positivity, fun r hr N j hj => ?_⟩
  obtain ⟨t,ht,he⟩ := exitLength_eq (hp r hr) a hj
  have ht' : t ∈ Icc 0 1 := ⟨(frac_mem hj.le).1.trans ht.1.le,
    ht.2.le.trans (frac_mem hj).2⟩
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt hj
  rw [le_div_iff₀' hN, ← abs_of_pos hN, ← abs_mul]
  exact .trans (by
    rw [he]
    exact hC (r, _, t) ⟨hr, frac_mem hj.le, ht'⟩) (le_max_right ..)

lemma tendsto_exitLength {α : Type*} {l : Filter α} (a : ℝ)
    {q : α → Sq n Unit} {N j : α → ℕ} {t : ℝ}
    (hq : Tendsto q l (𝓝 r)) (hN : Tendsto N l atTop)
    (hp : Pos r) (ht : t ∈ Icc 0 1)
    (hf : Tendsto (fun i => (j i : ℝ) / N i) l (𝓝 t))
    (hg : ∀ᶠ i in l, Pos (q i) ∧ j i < N i) :
    Tendsto (fun i => (N i : ℝ) * (exitLength a (q i) (N i) (j i) - 1))
      l (𝓝 (rate a r t)) := by
  have he : ∀ᶠ i in l, ∃ s ∈ Ioo ((j i : ℝ) / N i) (((j i + 1 : ℕ) : ℝ) / N i),
      (N i : ℝ) * (exitLength a (q i) (N i) (j i) - 1) =
        secant a (q i) ((j i : ℝ) / N i) s :=
    hg.mono fun i hi => exitLength_eq hi.1 a hi.2
  obtain ⟨S,hS,h⟩ := eventually_iff_exists_mem.mp he
  choose! s hs hs' using h
  have hf' : Tendsto (fun i => ((j i + 1 : ℕ) : ℝ) / N i) l (𝓝 t) := by
    simpa [add_div] using hf.add (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hN |>.inv_tendsto_atTop)
  have hs'' : Tendsto s l (𝓝 t) := tendsto_of_tendsto_of_tendsto_of_le_of_le' hf hf'
    (mem_of_superset hS fun i hi => (hs i hi).1.le)
    (mem_of_superset hS fun i hi => (hs i hi).2.le)
  rw [← secant_self hp a ht]
  exact ((continuousAt_secant a hp ht ht).tendsto.comp
    (hq.prodMk_nhds (hf.prodMk_nhds hs''))).congr' (mem_of_superset hS fun i hi => (hs' i hi).symm)

end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
