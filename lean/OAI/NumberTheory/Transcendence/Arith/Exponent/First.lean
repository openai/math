module

public import OAI.NumberTheory.Transcendence.Arith.Exponent.FirstSpec
public import OAI.NumberTheory.Transcendence.Arith.Exponent.Basic
import OAI.NumberTheory.Transcendence.CurvePeriods.Approx.Height
import Mathlib.Combinatorics.Pigeonhole

/-!
# First bounds on polynomial exponents

* The degree one Mahler exponent and irrationality.
* Elementary Dirichlet bound via pigeonholing boxes, for real
  and complex targets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Polynomial CurvePeriods.Approx Filter

def mahlerCandidate (z : ℂ) (d : ℕ) (f : ℤ[X]) : Prop :=
  f.natDegree ≤ d ∧ aeval z f ≠ 0

def mahlerError (z : ℂ) (f : ℤ[X]) : ℝ := ‖aeval z f‖

lemma mahler_levels (z : ℂ) (d : ℕ) : FiniteLevels (mahlerCandidate z d) supNorm :=
  fun H ↦ (finite_supNorm_le d H).subset fun _ hf ↦ ⟨hf.1.1,hf.2⟩

lemma mahler_natDegree_mono (z : ℂ) : Monotone (mahlerExponent z) := by
  intro d e h
  refine iSup₂_le fun w hw ↦ le_ordinaryExponent ?_
  refine Set.Infinite.mono ?_ hw
  rintro f ⟨⟨hf,hz⟩,hval⟩
  exact ⟨⟨hf.trans h,hz⟩,hval⟩

lemma ofReal_aeval (x : ℝ) (f : ℤ[X]) :
    (aeval x f : ℝ) = aeval (x : ℂ) f := by
  exact (aeval_algebraMap_apply ℂ x f).symm

lemma mahlerCandidate_real (x : ℝ) (d : ℕ) :
    mahlerCandidate x d = (fun f ↦ aeval x f ≠ 0 ∧ f.natDegree ≤ d) := by
  ext f
  rw [mahlerCandidate, ← ofReal_aeval]
  simp [and_comm]

lemma mahlerError_real (x : ℝ) :
    mahlerError x = (fun f ↦ |aeval x f|) := by
  ext f
  rw [mahlerError, ← ofReal_aeval, Complex.norm_real, Real.norm_eq_abs]

lemma mahlerCandidate_transcendental {z : ℂ} (h : Transcendental ℚ z) (d : ℕ) :
    mahlerCandidate z d = (fun f ↦ f ≠ 0 ∧ f.natDegree ≤ d) := by
  ext f
  exact ⟨fun ⟨hd,hf⟩ ↦ ⟨by rintro rfl; simp at hf,hd⟩,
    fun ⟨hf,hd⟩ ↦ ⟨hd,fun e ↦ h (isAlgebraic_of_aeval_eq_zero hf e)⟩⟩

lemma mahler_of_asymptotic {z : ℂ} {d : ℕ} {w : ℝ} (hw : 0 < w)
    (h : HasMinAsymptotic (mahlerCandidate z d) supNorm (mahlerError z) w) :
    mahlerExponent z d = w ∧ mahlerUniformExponent z d = w :=
  ⟨h.ordinary (mahler_levels _ _) hw, h.uniform⟩

/-! ## Irrationality exponent -/

variable {x p : ℝ}

lemma le_irrationalityExponent (h : LiouvilleWith p x) :
    (p : EReal) ≤ irrationalityExponent x := by
  by_contra! hlt
  obtain ⟨q,hq,hqp⟩ := EReal.exists_between_coe_real hlt
  exact hq.not_ge (le_iSup₂_of_le q
    (h.frequently_lt_rpow_neg (EReal.coe_lt_coe_iff.mp hqp)) le_rfl)

lemma one_le_irrationalityExponent (x : ℝ) : 1 ≤ irrationalityExponent x :=
  le_irrationalityExponent (liouvilleWith_one x)

lemma irrationalityExponent_eq (x : ℝ) :
    irrationalityExponent x = ⨆ p : ℝ, ⨆ (_ : LiouvilleWith p x), (p : EReal) := by
  refine le_antisymm ?_ (iSup₂_le fun _ ↦ le_irrationalityExponent)
  refine iSup₂_le fun p h ↦ le_iSup₂_of_le p ?_ le_rfl
  refine ⟨1,h.mono ?_⟩
  intro n hn
  rwa [one_div, ← Real.rpow_neg (Nat.cast_nonneg n)]

private def lin (a b : ℤ) : ℤ[X] := C a * X - C b

private lemma lin_degree (a b : ℤ) : (lin a b).natDegree ≤ 1 :=
  (natDegree_sub_le ..).trans (max_le
    ((natDegree_mul_le).trans (by simp)) (by simp))

private lemma lin_eval (a b : ℤ) (x : ℝ) :
    aeval x (lin a b) = a * x - b := by
  rw [lin, map_sub, map_mul, aeval_C, aeval_X, aeval_C]
  rfl

private lemma lin_height (a b : ℤ) : (lin a b).supNorm = max |(a : ℝ)| |(b : ℝ)| := by
  have h0 : ‖(lin a b).coeff 0‖ = |(b : ℝ)| := by
    rw [lin, coeff_sub, coeff_mul_X_zero, coeff_C_zero, zero_sub, norm_neg, Int.norm_eq_abs]
  have h1 : ‖(lin a b).coeff 1‖ = |(a : ℝ)| := by
    rw [lin, coeff_sub, coeff_C_mul, coeff_X_one, mul_one, coeff_C, ite_eq_right one_ne_zero,
      sub_zero, Int.norm_eq_abs]
  refine le_antisymm (supNorm_le_iff.mpr ?_) (max_le (h1.ge.trans (le_supNorm ..))
    (h0.ge.trans (le_supNorm ..)))
  rintro (_|_|i)
  · exact h0.le.trans (le_max_right ..)
  · exact h1.le.trans (le_max_left ..)
  · rw [coeff_eq_zero_of_natDegree_lt ((lin_degree ..).trans_lt (by omega)), norm_zero]
    exact (abs_nonneg _).trans (le_max_left ..)

private lemma height_control (n b : ℝ) {D : ℝ} (hD : 0 ≤ D) (hn : 0 ≤ n)
    (h : |n * x - b| ≤ D) :
    max n |b| ≤ (|x|+1)*n + D := by
  have hb : |b| ≤ |x| * n + D := by
    calc
      _ ≤ |n*x| + |n*x-b| := by simpa using abs_sub (n*x) (n*x-b)
      _ ≤ _ := by rw [abs_mul, abs_of_nonneg hn, mul_comm n]; gcongr
  rw [add_mul, one_mul]
  exact max_le (by linarith [mul_nonneg (abs_nonneg x) hn]) (hb.trans (by linarith))

private lemma trace_lin (x : ℝ) (f : ℤ[X]) (hf : f.natDegree ≤ 1) :
    ∃ (n : ℕ) (m : ℤ), f.supNorm = max (n : ℝ) |(m : ℝ)| ∧
      |aeval x f| = |n*x - m| := by
  obtain ⟨a,b,rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hf
  rw [show C a * X + C b = lin a (-b) by rw [lin,map_neg,sub_neg_eq_add]]
  generalize -b = b
  rw [lin_height, lin_eval]
  have hcast : (a.natAbs : ℝ) = |(a : ℝ)| := by rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rcases le_total 0 (a : ℝ) with ha | ha
  · exact ⟨a.natAbs,b, by rw [hcast, abs_of_nonneg ha]; exact ⟨rfl,rfl⟩⟩
  · refine ⟨a.natAbs,-b,?_⟩
    rw [hcast, Int.cast_neg, abs_neg, abs_of_nonpos ha, neg_mul, neg_sub_neg]
    exact ⟨rfl, abs_sub_comm ..⟩

private lemma error_iff {n : ℕ} {m : ℤ} {w C : ℝ} (hn : 0 < (n : ℝ)) :
    (x ≠ m / n ∧ |x - m / n| < C / (n:ℝ) ^ (1+w)) ↔
      0 < |n*x - m| ∧ |n*x - m| < C * (n:ℝ) ^ (-w) := by
  rw [← mul_lt_mul_iff_right₀ hn, ← sub_ne_zero, ← abs_pos, ← mul_pos_iff_of_pos_left hn]
  have h : n * |x - m / n| = |n*x - m| := by
    nth_rw 1 [← abs_of_pos hn]
    rw [← abs_mul, mul_sub, mul_div_cancel₀ _ hn.ne']
  rw [h, Real.rpow_add hn, Real.rpow_one, Real.rpow_neg hn.le]
  rw [div_mul_eq_div_div, ← mul_div_assoc, mul_div_cancel₀ _ hn.ne', div_eq_mul_inv]

private lemma le_mahler_one {w : ℝ} (hw : 0 ≤ w) (hl : LiouvilleWith (1+w) x) :
    (w : EReal) ≤ mahlerExponent x 1 := by
  change (w : EReal) ≤ ordinaryExponent (mahlerCandidate x 1) supNorm (mahlerError x)
  rw [mahlerCandidate_real, mahlerError_real]
  obtain ⟨C,hC,hfreq⟩ := hl.exists_pos
  let A := |x| + 1 + C
  have hA : 0 < A := by unfold A; positivity
  apply le_ordinaryExponent_of_arbitrarily
  refine ⟨C * A ^ w, fun B ↦ ?_⟩
  obtain ⟨n,⟨hn,m,hm⟩,hB⟩ := (hfreq.and_eventually (tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop B))).exists
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn1
  obtain ⟨hp,herr⟩ := (error_iff hn0).mp hm
  have hC' := herr.le.trans (mul_le_of_le_one_right hC.le
    (Real.rpow_le_one_of_one_le_of_nonpos hn1 (neg_nonpos.mpr hw)))
  refine ⟨lin n m, ?_⟩
  rw [lin_height, lin_eval, Int.cast_natCast, abs_of_pos hn0]
  refine ⟨⟨abs_pos.mp hp, lin_degree ..⟩, hB.trans_le (le_max_left ..), herr.le.trans ?_⟩
  have hhi : max (n : ℝ) |(m : ℝ)| ≤ A * n :=
    (height_control _ _ hC.le hn0.le hC').trans (by
      rw [show A = |x| + 1 + C from rfl, add_mul _ C]
      gcongr; exact le_mul_of_one_le_right hC.le hn1)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  calc
    _ = A ^ w * (A * n) ^ (-w) := by
          rw [Real.mul_rpow hA.le hn0.le, ← mul_assoc, ← Real.rpow_add hA,
            add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (hn0.trans_le (le_max_left ..)) hhi (neg_nonpos.mpr hw))
      (Real.rpow_nonneg hA.le _)

private lemma one_add_le_irr {w : ℝ} (hw : 0 ≤ w)
    (h : (w : EReal) < mahlerExponent x 1) :
    1 + (w : EReal) ≤ irrationalityExponent x := by
  rw [← EReal.coe_one, ← EReal.coe_add]
  apply le_irrationalityExponent
  refine ⟨1, frequently_atTop.mpr fun B ↦ ?_⟩
  let A := (|x| + 1) * B + 1
  obtain ⟨f,⟨hd,hf⟩,hH,herr⟩ := exists_of_lt_ordinaryExponent h (mahler_levels x 1) A
  obtain ⟨n,m,hheight,he⟩ := trace_lin x f hd
  have hp : 0 < |n*x - m| := by
    rw [← he, abs_pos, ← Complex.ofReal_ne_zero, ofReal_aeval]
    exact hf
  rw [← ofReal_aeval, Complex.norm_real, Real.norm_eq_abs, he] at herr
  have h1 : 1 ≤ f.supNorm := one_le_supNorm (by rintro rfl; simp at hf)
  have hnB : (B : ℝ) < n := by
    rw [hheight] at hH
    simpa [A, mul_lt_mul_iff_right₀ (by positivity : 0 < |x| + 1)] using
      hH.trans_le (height_control n m zero_le_one (Nat.cast_nonneg n)
        (herr.le.trans (Real.rpow_le_one_of_one_le_of_nonpos h1 (neg_nonpos.mpr hw))))
  have hn := (Nat.cast_nonneg B).trans_lt hnB
  refine ⟨n, by exact_mod_cast hnB.le, m, (error_iff hn).mpr ⟨hp,?_⟩⟩
  rw [one_mul]
  exact herr.trans_le (Real.rpow_le_rpow_of_nonpos hn
    (by rw [hheight]; exact le_max_left ..) (neg_nonpos.mpr hw))

lemma irrationalityExponent_eq_one_add (x : ℝ) :
    irrationalityExponent x = 1 + mahlerExponent x 1 := by
  apply le_antisymm
  · rw [irrationalityExponent_eq]
    refine iSup₂_le fun p hp ↦ ?_
    rcases le_total 1 p with hp' | hp'
    · obtain ⟨w,rfl,hw⟩ : ∃ w, p = 1 + w ∧ 0 ≤ w := ⟨p-1,by ring,by linarith⟩
      rw [EReal.coe_add, EReal.coe_one]
      gcongr; exact le_mahler_one hw hp
    · have h0 : (0 : EReal) ≤ mahlerExponent x 1 :=
        le_mahler_one (w := 0) le_rfl (by simpa using liouvilleWith_one x)
      exact le_trans (by exact_mod_cast hp' : (p : EReal) ≤ 1)
        (by simpa using add_le_add (le_refl (1 : EReal)) h0)
  · have eq {a b : EReal} : a ≤ b - 1 ↔ a + 1 ≤ b :=
      EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot 1)) (Or.inl (EReal.coe_ne_top 1))
    rw [add_comm, ← eq]
    by_contra! hlt
    obtain ⟨w,hw,h⟩ := EReal.exists_between_coe_real hlt
    have hw0 : 0 ≤ w := EReal.coe_nonneg.mp (le_trans (by
      rw [eq, zero_add]
      exact one_le_irrationalityExponent x) hw.le)
    apply hw.not_ge
    rw [eq, add_comm]
    exact one_add_le_irr hw0 h

theorem FirstFormula.assemblyStep : FirstFormula :=
  ⟨irrationalityExponent_eq_one_add, irrationalityExponent_eq⟩

/-! ## Dirichlet pigeonhole argument -/

/-- If more than M^n values in [-R,R]^n there is a close pair. -/
lemma close_pair {α ι : Type*} [Fintype α] [Fintype ι] (f : α → ι → ℝ) {R M : ℝ}
    (hR : 0 < R) (hf : ∀ x i, |f x i| ≤ R)
    (hM : 1 ≤ M) (hc : M ^ Fintype.card ι < Fintype.card α) :
    ∃ x y, x ≠ y ∧ ∀ i, |f x i - f y i| ≤ 4 * R / M := by
  classical
  let d := 4 * R / M
  have hd : 0 < d := by unfold d; positivity
  let g (x : α) (i : ι) := (f x i + R) / d
  have hg (x i) : 0 ≤ g x i := div_nonneg
    (by linarith [(abs_le.mp (hf x i)).1]) hd.le
  have hbin (x i) : ⌊g x i⌋₊ < ⌊M⌋₊ := by
    have hlt : g x i ≤ M / 2 := by
      apply (div_le_iff₀ hd).mpr
      have hp : M ≠ 0 := by positivity
      rw [show M / 2 * d = 2 * R by unfold d; field_simp; ring]
      linarith [(abs_le.mp (hf x i)).2]
    have h1 : (1 : ℝ) ≤ ⌊M⌋₊ := by exact_mod_cast Nat.le_floor (a := M) (n := 1) (by simpa)
    apply (Nat.cast_lt (α := ℝ)).mp
    linarith [Nat.floor_le (hg x i), Nat.lt_floor_add_one M]
  have hc' : Fintype.card (ι → Fin ⌊M⌋₊) < Fintype.card α := by
    rw [Fintype.card_fun, Fintype.card_fin]
    apply (Nat.cast_lt (α := ℝ)).mp
    rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (zero_le_one.trans hM)) _).trans_lt hc
  obtain ⟨x,y,hxy,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun x i ↦ (⟨_,hbin x i⟩ : Fin ⌊M⌋₊)) hc'
  refine ⟨x,y,hxy,fun i ↦ ?_⟩
  have hfloor : ⌊g x i⌋₊ = ⌊g y i⌋₊ := congr_arg Fin.val (congrFun he i)
  change _ ≤ d
  rw [← div_le_one hd, ← abs_of_pos hd, ← abs_div,
    show (f x i - f y i) / d = g x i - g y i by simp [g, ← sub_div]]
  have hx := Nat.floor_le (hg x i)
  have hx' := Nat.lt_floor_add_one (g x i)
  rw [hfloor] at hx hx'
  rw [abs_le]
  constructor <;> linarith [Nat.floor_le (hg y i), Nat.lt_floor_add_one (g y i)]

open scoped Classical in
def targetDim (z : ℂ) : ℕ := if z.im = 0 then 1 else 2

lemma close_pair_complex {α : Type*} [Fintype α] (f : α → ℂ) (z : ℂ)
    (hr : z.im = 0 → ∀ x, (f x).im = 0) {R M : ℝ}
    (hR : 0 < R) (hf : ∀ x, ‖f x‖ ≤ R)
    (hM : 1 ≤ M) (hc : M ^ targetDim z < Fintype.card α) :
    ∃ x y, x ≠ y ∧ ‖f x - f y‖ ≤ 8 * R / M := by
  let g (x : α) (i : Fin (targetDim z)) := if i.val = 0 then (f x).re else (f x).im
  obtain ⟨x,y,hxy,he⟩ := close_pair g hR (fun x i ↦ by
    unfold g; split
    · exact (Complex.abs_re_le_norm _).trans (hf x)
    · exact (Complex.abs_im_le_norm _).trans (hf x)) hM (by simpa)
  have h0 : 0 < targetDim z := by unfold targetDim; split <;> decide
  have hre : |(f x - f y).re| ≤ 4 * R / M := he ⟨0,h0⟩
  have him : |(f x - f y).im| ≤ 4 * R / M := by
    by_cases hz : z.im = 0
    · rw [Complex.sub_im, hr hz, hr hz, sub_self, abs_zero]; positivity
    · exact he ⟨1,by simp [targetDim, hz]⟩
  refine ⟨x,y,hxy,(Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  exact (add_le_add hre him).trans (le_of_eq (by ring))

def dirichlet (z : ℂ) (d : ℕ) : ℝ :=
  if z.im = 0 then d else ((d+1 : ℝ)/2 - 1)

lemma dirichlet_eq (z : ℂ) (d : ℕ) :
    dirichlet z d = (d+1 : ℝ) / targetDim z - 1 := by
  unfold dirichlet targetDim
  split <;> push_cast <;> ring

theorem dirichlet_bound (z : ℂ) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 1 ≤ H →
      ∃ f : ℤ[X], f ≠ 0 ∧ f.natDegree ≤ d ∧ f.supNorm ≤ H ∧
        ‖aeval z f‖ ≤ C * H ^ (-dirichlet z d) := by
  let D := 1 + ∑ i : Fin (d+1), ‖z‖ ^ (i : ℕ)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨8 * D, by positivity, fun H hH ↦ ?_⟩
  have hp := zero_lt_one.trans_le hH
  let α := Fin (d+1) → Fin (⌊H⌋₊+1)
  let v (x : α) (i) : ℤ := (x i).val
  have hv (x i) : 0 ≤ (v x i : ℝ) ∧ (v x i : ℝ) ≤ H := by
    simp only [v, Int.cast_natCast]
    exact ⟨Nat.cast_nonneg _, (Nat.cast_le.mpr (Nat.le_of_lt_succ (x i).isLt)).trans
      (Nat.floor_le hp.le)⟩
  let f (x : α) := aeval z (ofVec (v x))
  have hr (h : z.im = 0) (x) : (f x).im = 0 := by
    have e : (z.re : ℂ) = z := by apply Complex.ext <;> simp [h]
    unfold f; rw [← e, ← ofReal_aeval, Complex.ofReal_im]
  have hf (x) : ‖f x‖ ≤ H * D := by
    rw [show f x = _ from aeval_ofVec z _]
    unfold D; rw [mul_add, mul_one, Finset.mul_sum]
    refine (norm_sum_le ..).trans ((Finset.sum_le_sum (fun i _ ↦ ?_)).trans
      (le_add_of_nonneg_left hp.le))
    rw [norm_mul, norm_pow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    change ‖(v x i : ℂ)‖ ≤ H
    rw [Complex.norm_intCast]
    exact (abs_of_nonneg (hv x i).1).trans_le (hv x i).2
  let a := (d+1 : ℝ) / targetDim z
  have hc : (H ^ a) ^ targetDim z < (Fintype.card α : ℝ) := by
    have h0 : 0 < targetDim z := by unfold targetDim; split <;> decide
    unfold a α
    rw [← Real.rpow_mul_natCast hp.le,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr h0.ne'),
      show (d+1 : ℝ) = (Nat.succ d : ℝ) by simp, Real.rpow_natCast, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    exact pow_lt_pow_left₀ (Nat.lt_floor_add_one H) hp.le (Nat.succ_ne_zero d)
  obtain ⟨x,y,hxy,he⟩ := close_pair_complex f z hr (by positivity) hf
    (Real.one_le_rpow hH (by unfold a; positivity)) hc
  refine ⟨ofVec (v x - v y), ?_, natDegree_ofVec_le _, ?_, ?_⟩
  · intro hz; rw [ofVec_eq_zero, sub_eq_zero] at hz
    exact hxy (funext fun i ↦ Fin.ext (Int.ofNat_inj.mp (congrFun hz i)))
  · rw [supNorm_ofVec, pi_norm_le_iff_of_nonneg hp.le]
    intro i
    rw [Pi.sub_apply, Int.norm_eq_abs, Int.cast_sub, abs_le]
    constructor <;> linarith [hv x i, hv y i]
  · rw [map_sub, map_sub, dirichlet_eq, neg_sub, Real.rpow_sub hp, Real.rpow_one]
    exact he.trans (le_of_eq (by unfold a; ring))

theorem dirichlet_minUpper {z : ℂ} (ht : Transcendental ℚ z) (d : ℕ) :
    MinUpper (mahlerCandidate z d) supNorm (mahlerError z) (dirichlet z d) := by
  obtain ⟨C,hC,h⟩ := dirichlet_bound z d
  rw [mahlerCandidate_transcendental ht]
  refine MinUpper.of_const fun w hw ↦ ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with H hH
  obtain ⟨f,hne,hd,hheight,hval⟩ := h H hH
  exact ⟨f,⟨hne,hd⟩,hheight,hval.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hH (neg_le_neg hw.le)) hC.le)⟩

theorem dirichlet_le_mahler {z : ℂ} (ht : Transcendental ℚ z) {d : ℕ} (h : 0 < dirichlet z d) :
    (dirichlet z d : EReal) ≤ mahlerExponent z d :=
  (dirichlet_minUpper ht d).le_ordinary (mahler_levels _ _)
    (fun _ hf ↦ norm_pos_iff.mpr hf.2) h

theorem mahlerType_pos {z : ℂ} (ht : Transcendental ℚ z) : 0 < mahlerType z := by
  refine lt_of_lt_of_le (EReal.coe_pos.mpr (by norm_num : (0:ℝ)<1/4)) (le_mahlerType ?_)
  filter_upwards [eventually_ge_atTop 2] with d hd
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hw : (1:ℝ)/4*d ≤ dirichlet z d := by unfold dirichlet; split <;> linarith
  exact (EReal.coe_le_coe_iff.mpr hw).trans (dirichlet_le_mahler ht (by linarith))

end OAI.NumberTheory.Transcendence.Arith
