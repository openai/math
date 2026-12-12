module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.GammaDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Ring
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.UnitsDefs
public import OAI.NumberTheory.Transcendence.Exponential.Fields.Gamma

/-!
# Gamma multiplication table modulo KZ periods

With coefficients in KZ periods, products of Γ-values have the expected
form with respect to a grading in ℚ/ℤ. We use the real beta integral and
reflection (shared with Paper 3). Here we also prove a lower bound: no
individual value in nonzero degree can belong to the fraction field
(using degree on periods).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.KZ.Gamma

open Set Filter Topology

open IntermediateField
open scoped Real

open Geo MeasureTheory

variable {a b : ℚ}

def powF (q : ℚ) (x : ℝ) : ℝ := |x|^(q:ℝ)

def betaFn (a b : ℚ) (x : ℝ) : ℝ := powF (a-1) x * powF (b-1) (1-x)

def beta (a b : ℚ) : ℂ :=
  (∫ x in Ioo 0 1, betaFn a b x : ℝ)

def betaIntegral (a b : ℚ) (x : Space 1) : ℂ :=
  ((Ioo 0 1).indicator (betaFn a b) (x 0) : ℝ)

lemma powF_graph (q : ℚ) (x y : ℝ) :
    powF q x = y ↔ 0 ≤ y ∧ |x|^q.num = y^q.den := by
  have h : 0 ≤ powF q x := Real.rpow_nonneg (abs_nonneg _) _
  have hp : |x|^q.num = (powF q x)^q.den := by
    rw [powF, ← Real.rpow_mul_natCast (abs_nonneg _), ← Real.rpow_intCast]
    congr
    exact_mod_cast q.mul_den_eq_num.symm
  rw [hp]
  exact ⟨by rintro rfl; exact ⟨h, rfl⟩,
    fun e => (pow_left_inj₀ h e.1 q.den_nz).mp e.2⟩

@[sadef] lemma sa_powF (q : ℚ) : SA ∅ (powF q) := by
  simp only [SA.graph_iff (f := powF q), powF_graph]
  sadef

lemma sa_beta (a b) : SA ∅ (betaIntegral a b) := by
  unfold betaIntegral betaFn
  sadef

lemma gamma_beta (ha : 0 < a) (hb : 0 < b) :
    Integrates (betaIntegral a b) (beta a b) ∧
    gamma a * gamma b = beta a b * gamma (a+b) := by
  obtain ⟨hi, eq⟩ := Exponential.real_beta_integral (show (0:ℝ) < a by exact_mod_cast ha)
    (show (0:ℝ) < b by exact_mod_cast hb)
  have e : EqOn (fun x : ℝ => x^((a:ℝ)-1) * (1-x)^((b:ℝ)-1)) (betaFn a b) (Ioo 0 1) := by
    intro x hx
    simp [betaFn, powF, abs_of_pos hx.1, abs_of_pos (sub_pos.mpr hx.2)]

  constructor
  · let f := (Ioo 0 1).indicator (betaFn a b)
    have hf : Integrable f := (integrable_indicator_iff measurableSet_Ioo).mpr
      (hi.congr_fun e measurableSet_Ioo)
    let π₁ := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
    have mp : MeasurePreserving π₁ := volume_preserving_piUnique _
    rw [beta, ← integral_indicator measurableSet_Ioo, ← mp.integral_comp π₁.measurableEmbedding]
    exact Integrates.real ((mp.integrable_comp_emb π₁.measurableEmbedding).mpr hf)
  · rw [setIntegral_congr_fun measurableSet_Ioo e] at eq
    rw [mul_comm (beta ..)]
    simpa [gamma, beta, ← Complex.Gamma_ofReal] using congrArg Complex.ofReal eq

lemma beta_mem [SA.QE] (ha : 0 < a) (hb : 0 < b) :
    beta a b ∈ periodRing := (gamma_beta ha hb).1.mem (sa_beta _ _)

lemma nonpole_pos (ha : 0 < a) : nonpole a := by
  intro n
  exact ne_of_gt ((neg_nonpos.mpr (Nat.cast_nonneg _)).trans_lt ha)

lemma ne_zero_iff : gamma a ≠ 0 ↔ nonpole a := by
  rw [gamma, Ne, Complex.Gamma_eq_zero_iff, not_exists]
  unfold nonpole
  norm_cast

theorem assemblyStepPiPeriod [SA.QE] : PiPeriod := by
  have h : beta (1/2) (1/2) = π := by
    have e := (gamma_beta (show (0:ℚ)<1/2 by norm_num) (show (0:ℚ)<1/2 by norm_num)).2
    have r := Complex.Gamma_mul_Gamma_one_sub (1/2)

    rw [mul_one_div, Complex.sin_pi_div_two] at r
    norm_num [gamma] at e r
    exact e.symm.trans r
  rw [PiPeriod, ← h]
  exact beta_mem (by norm_num) (by norm_num)

/-! ## Normalized positive arguments -/

def rising (a : ℚ) (n : ℕ) : ℚ := ∏ i ∈ Finset.range n, (a+i)

lemma gamma_down (a : ℚ) : gamma a = gamma (a+1) / a := by
  by_cases ha : a=0
  · subst a; simp [gamma]
  have : (a:ℂ) ≠ 0 := by exact_mod_cast ha
  simp [gamma, Complex.Gamma_add_one _ this, this]

lemma gamma_shift (a : ℚ) (n : ℕ) :
    gamma a = gamma (a+n) / rising a n := by
  induction n with
  | zero => simp [rising]
  | succ n ih =>
    rw [ih, gamma_down (a+n)]
    simp [rising, Finset.prod_range_succ, add_assoc, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

lemma gamma_ratio {a b : ℚ} (hb : 0 < b) (m n : ℕ) (e : a+m=b+n) :
    gamma a / gamma b = ↑(rising b n / rising a m) := by
  have h : gamma (b+n) ≠ 0 := ne_zero_iff.mpr (nonpole_pos (by positivity))
  rw [gamma_shift a m, gamma_shift b n, e, Rat.cast_div]
  rw [div_div_div_comm, div_self h, one_div, inv_div]

def arg (d : Degree) : ℚ := AddCircle.equivIoc 1 0 d

lemma arg_pos (d) : 0 < arg d := (AddCircle.equivIoc 1 0 d).prop.1
lemma arg_le (d) : arg d ≤ 1 := by
  simpa [arg] using (AddCircle.equivIoc 1 0 d).prop.2
lemma arg_coe (ha : a ∈ Ioc 0 1) : arg a = a :=
  AddCircle.equivIoc_coe_of_mem (by simpa)

@[simp] lemma coe_arg (d : Degree) : ↑(arg d)=d := AddCircle.coe_equivIoc

def g (d : Degree) : ℂ := gamma (arg d)

lemma g_ne (d) : g d ≠ 0 := ne_zero_iff.mpr (nonpole_pos (arg_pos d))
lemma g_coe (ha : a ∈ Ioc 0 1) : g a = gamma a := by rw [g, arg_coe ha]

@[simp] lemma g_zero : g 0=1 := by
  rw [← AddCircle.coe_period, g_coe (by norm_num), gamma]
  simp

lemma degree_zero_iff : (a : Degree)=0 ↔ ∃ m : ℤ, a=m := by
  rw [AddCircle.coe_eq_zero_iff]
  simp [eq_comm]

lemma shifts_iff : (a : Degree)=b ↔ ∃ m n : ℕ, a+m=b+n := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, degree_zero_iff]
  constructor
  · rintro ⟨(m|m), h⟩
    · change a-b = ((m:ℤ):ℚ) at h
      exact ⟨0, m, by push_cast at *; linarith⟩
    · exact ⟨m+1, 0, by push_cast at *; linarith⟩
  · rintro ⟨m, n, h⟩
    exact ⟨(n:ℤ)-m, by push_cast; linarith⟩

lemma gamma_div_mem (a : ℚ) : gamma a / g a ∈ periodRing := by
  obtain ⟨m, n, e⟩ := shifts_iff.mp (coe_arg (a:Degree)).symm
  rw [g, gamma_ratio (arg_pos _) m n e]
  exact_mod_cast periodRing.algebraMap_mem (algebraMap ℚ qbar _)

lemma g_mul (d e : Degree) :
    g d * g e / g (d+e) =
      beta (arg d) (arg e) * (gamma (arg d+arg e) / g (↑(arg d+arg e))) := by
  rw [AddCircle.coe_add, coe_arg, coe_arg, ← mul_div_assoc]
  rw [← (gamma_beta (arg_pos d) (arg_pos e)).2]
  rfl

lemma mul_div_mem [SA.QE] (d e) : g d * g e / g (d+e) ∈ periodRing := by
  rw [g_mul]
  exact mul_mem (beta_mem (arg_pos d) (arg_pos e)) (gamma_div_mem _)

lemma ratio_prod (d e) (x y : ℂ) :
    x*y / g (d+e) = (x/g d) * (y/g e) * (g d * g e / g (d+e)) := by
  field_simp [g_ne]

lemma pow_div_mem [SA.QE] (d : Degree) (n : ℕ) :
    (g d)^n / g (n • d) ∈ periodRing := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, succ_nsmul, ratio_prod, div_self (g_ne _), mul_one]
    exact mul_mem ih (mul_div_mem _ _)

theorem product [SA.QE] (args : List ℚ) (hint : ∃ m : ℤ, args.sum=m) :
    (args.map gamma).prod ∈ periodRing := by
  suffices (args.map gamma).prod / g args.sum ∈ periodRing from
    by simpa [degree_zero_iff.mpr hint] using this
  clear hint
  induction args with
  | nil => simp
  | cons a args ih =>
    rw [List.sum_cons, List.map_cons, List.prod_cons, AddCircle.coe_add, ratio_prod]
    exact mul_mem (mul_mem (gamma_div_mem _) ih) (mul_div_mem _ _)

lemma refl {d : Degree} (hd : d ≠ 0) :
    ∃ c : qbar, g d * g (-d) = (c:ℂ) * π := by
  have : arg d < 1 := (arg_le d).lt_of_ne (by
    intro h
    exact hd (by rw [← coe_arg d, h, AddCircle.coe_period]))
  have hx : 1-arg d ∈ Ioc 0 1 := ⟨by linarith, by linarith [arg_pos d]⟩
  have hm := g_coe hx
  rw [AddCircle.coe_sub, AddCircle.coe_period, coe_arg, zero_sub] at hm
  rw [hm]
  simpa [g, gamma] using Exponential.Gamma_rat_reflection (arg d)

lemma pi_pow_dvd [SA.QE] {d : Degree} (hd : d ≠ 0) {n : ℕ} (hn : 0 < n) (hz : n • d = 0) :
    ∃ b ∈ periodRing, (g d)^n = π * b := by
  obtain ⟨c, hc⟩ := refl hd
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have he : n • d = -d := by simpa [eq_neg_iff_add_eq_zero, succ_nsmul] using hz
  refine ⟨c * (g d ^ n / g (n • d)), mul_mem (periodRing.algebraMap_mem c) (pow_div_mem _ _), ?_⟩
  rw [he, pow_succ', ← mul_assoc, mul_comm (π:ℂ), ← hc]
  field_simp [g_ne]

/-! ## π cost lower bound -/

lemma addOrder (a : ℚ) : addOrderOf (a:Degree) = a.den := by
  simpa using AddCircle.addOrderOf_coe_rat (p:=(1:ℚ)) (q := a)

lemma addOrder_pos (d : Degree) : 0 < addOrderOf d := by
  rw [← coe_arg d, addOrder]
  exact Rat.den_pos _

class Lower : Prop where
  not_mem {d : Degree} (hd : d ≠ 0) : g d ∉ K

section
variable (D : ℂ → ℕ)
variable (hD : ∀ x ∈ periodRing, ∀ y ∈ periodRing, x*y ≠ 0 → D (x*y) = D x + D y)
include hD

private lemma D_one : D 1 = 0 := by
  have h := hD _ (one_mem _) _ (one_mem _) (by simp)
  rw [mul_one] at h
  omega

private lemma D_alg (c : qbar) (hne : (c:ℂ) ≠ 0) : D c = 0 := by
  have h' : ((c:ℂ))⁻¹ ∈ periodRing := periodRing.algebraMap_mem (c⁻¹)
  have h := hD c (periodRing.algebraMap_mem c) _ h' (by simp [hne])
  rw [mul_inv_cancel₀ hne, D_one D hD] at h
  omega

private lemma D_pow {x} (hx : x ∈ periodRing) (hne : x ≠ 0) (n : ℕ) :
    D (x^n) = n * D x := by
  induction n with
  | zero => simp [D_one D hD]
  | succ n ih =>
    rw [pow_succ, hD _ (pow_mem hx _) _ hx (mul_ne_zero (pow_ne_zero _ hne) hne), ih]
    ring

private lemma dvd_D {x} (hx : x ∈ K) (hne : x ≠ 0) {n : ℕ}
    (hn : x^n ∈ periodRing) : n ∣ D (x^n) := by
  obtain ⟨a, ha, b, hb, e⟩ := mem_periodField_iff.mp hx
  obtain ⟨na, nb⟩ := div_ne_zero_iff.mp (e.symm.trans_ne hne)
  have h : D (x^n) + n * D b = n * D a := by
    rw [← D_pow D hD hb nb, ← D_pow D hD ha na (n := n), ← hD _ hn _ (pow_mem hb _), ← mul_pow,
      (eq_div_iff nb).mp e]
    exact mul_ne_zero (pow_ne_zero _ hne) (pow_ne_zero _ nb)
  rw [Nat.dvd_add_iff_left (dvd_mul_right n (D b)), h]
  exact dvd_mul_right _ _

end

theorem assemblyStepGammaLower [SA.QE] (cost : PiCost) : Lower where
  not_mem {d} hd hm := by
    have pi_mem := assemblyStepPiPeriod
    obtain ⟨D, hD, dp⟩ := cost
    let n := addOrderOf d
    have pos {e : Degree} (he : e ≠ 0) (hz : n • e = 0) :
        g e ^ n ∈ periodRing ∧ 0 < D (g e ^ n) := by
      obtain ⟨b, hb, h⟩ := pi_pow_dvd he (addOrder_pos d) hz
      have hn := h.symm.trans_ne (pow_ne_zero n (g_ne e))
      rw [h, hD _ pi_mem _ hb hn, dp]
      exact ⟨mul_mem pi_mem hb, by omega⟩
    have hz : n • d = 0 := addOrderOf_nsmul_eq_zero _
    obtain ⟨ha, pa⟩ := pos hd hz
    obtain ⟨hb, pb⟩ := pos (neg_ne_zero.mpr hd) (by rw [smul_neg, hz, neg_zero])
    have le := Nat.le_of_dvd pa (dvd_D D hD hm (g_ne _) ha)
    obtain ⟨c, hc⟩ := refl hd
    have cn := hc.symm.trans_ne (mul_ne_zero (g_ne _) (g_ne _))
    have ca : (c:ℂ) ∈ periodRing := periodRing.algebraMap_mem c
    have cm := mul_mem ca pi_mem
    have eq : D (g d ^ n) + D (g (-d) ^ n) = n := by
      rw [← hD _ ha _ hb, ← mul_pow, hc, D_pow D hD cm cn,
        hD _ ca _ pi_mem cn,
        D_alg D hD c (left_ne_zero_of_mul cn), dp, zero_add, mul_one]
      exact mul_ne_zero (pow_ne_zero _ (g_ne _)) (pow_ne_zero _ (g_ne _))
    omega

end OAI.NumberTheory.Transcendence.KZ.Gamma
