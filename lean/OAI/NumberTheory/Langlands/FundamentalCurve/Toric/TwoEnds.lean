module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Reach
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Paid
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Screen
import OAI.NumberTheory.Langlands.PlacesBasic
import Mathlib.Tactic.LinearCombination

/-!
# Truncated windows

For §18, alternate forms for the projection to a middle window. They
agree on a specified jet and are supported near one or other end.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open OC Filter AddMonoidAlgebra Real

section

variable {R : Type} [CommRing R]

/-- Truncated expansion of `x^n` around `y`, keeping orders < `k`. -/
def clip (x y : R) : ℕ → ℕ → R
  | 0, 0 => 0
  | 0, _+1 => 1
  | _+1, 0 => 0
  | n+1, k+1 => y * clip x y n (k+1) + (x-y) * clip x y n k

lemma clip_zero (x y : R) (n : ℕ) : clip x y n 0 = 0 := by cases n <;> rfl

lemma clip_agree {x y e : R} (h : e ∣ x - y) (n k : ℕ) :
    e^k ∣ x^n - clip x y n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [clip]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [clip, show x^(n+1) = y * x^n + (x-y) * x^n by ring,
        add_sub_add_comm, ← mul_sub, ← mul_sub]
      apply dvd_add (dvd_mul_of_dvd_right (ih _) _)
      rw [pow_succ']
      exact mul_dvd_mul h (ih _)


lemma clip_degree {x y : R[PairN]} (hx : Homog wt 2 x) (hy : Homog wt 2 y) (n k : ℕ) :
    Homog wt (2 * n) (clip x y n k) := by
  induction n generalizing k with
  | zero =>
    cases k
    · exact .zero
    · exact .one
  | succ n ih =>
    cases k
    · exact .zero
    rw [clip, Nat.mul_succ, Nat.add_comm]
    exact (hy.mul (ih _)).add ((hx.sub hy).mul (ih _))

/-- Support is near the y-exponent (all but <k factors have this exponent).
x and y have second exponents in [0, 2]. -/
lemma clip_support {x y : R[PairN]} {j : ℕ} (hj : j ≤ 2)
    (hx : On (fun p => p.2 ≤ 2) x) (hy : On (fun p => p.2 = j) y) (n k : ℕ) :
    On (fun p => p.2 ≤ j * n + 2 * k ∧ j * n ≤ p.2 + 2 * k) (clip x y n k) := by
  have hd : On (fun p => p.2 ≤ 2) (x - y) := hx.sub (hy.mono (fun _ h => h.le.trans hj))
  induction n generalizing k with
  | zero =>
    cases k
    · exact On.zero
    · exact On.single (by simp)
  | succ n ih =>
    cases k
    · exact On.zero
    rw [clip, Nat.mul_succ]
    exact (hy.mul (ih _) (by intros; rw [Prod.snd_add]; omega)).add
      (hd.mul (ih _) (by intros; rw [Prod.snd_add]; omega))

end

variable {K : Type} [Field K] [NumberField K] {v : Place K}

private lemma arch_nonneg : 0 ≤ archFee 1 v := by cases v <;> simp [archFee]

private lemma arch_add {x y : K[PairN]} {b : ℝ}
    (hx : PolyBound v.abv x (exp b)) (hy : PolyBound v.abv y (exp b)) :
    PolyBound v.abv (x + y) (exp (b + archFee 1 v)) := by
  cases v with
  | finite v => simpa [archFee] using hx.add_na v.isNonarchimedean hy
  | infinite _ =>
    apply (hx.add hy).mono
    rw [← mul_two, archFee, exp_add]
    exact mul_le_mul_of_nonneg_left
      (by simpa [one_add_one_eq_two] using add_one_le_exp 1) (exp_pos _).le

lemma clip_height {x y : K[PairN]} {b : ℝ}
    (hx : PolyBound v.abv x 1) (hy : PolyBound v.abv y (exp b)) (n k : ℕ) :
    PolyBound v.abv (clip x y n k)
      (exp (n * (b + archFee 1 v) + k * (|b| + archFee 1 v))) := by
  have harch := arch_nonneg (v := v)
  have hd : PolyBound v.abv (x - y) (exp ((b + |b|) + archFee 1 v)) := by
    rw [sub_eq_add_neg]
    exact arch_add (hx.mono (one_le_exp (by linarith [neg_le_abs b])))
      (hy.neg.mono (exp_le_exp.mpr (le_add_of_nonneg_right (abs_nonneg _))))
  induction n generalizing k with
  | zero =>
    cases k
    · exact PolyBound.zero.mono (exp_pos _).le
    · exact PolyBound.one.mono (one_le_exp (by rw [Nat.cast_zero, zero_mul, zero_add]; positivity))
  | succ n ih =>
    cases k with
    | zero => exact PolyBound.zero.mono (exp_pos _).le
    | succ k =>
      rw [clip, Nat.cast_succ, add_mul, one_mul, ← add_assoc, add_right_comm _ (archFee 1 v)]
      apply arch_add
      · refine (hy.mul (ih _)).mono ?_
        rw [← exp_add, ← add_assoc, add_comm b]
      · refine (hd.mul (ih _)).mono ?_
        rw [← exp_add, Nat.cast_succ]
        exact le_of_eq (congrArg exp (by ring))

inductive Side where
  | left | right

def Side.power : Side → ℕ
  | .left => 0
  | .right => 2

def Side.ratio (i : Side) (x : K) : K := match i with
  | .left => x
  | .right => x⁻¹

def Side.bill (i : Side) (v : Place K) (x : K) : ℝ := log (v.abv (i.ratio x))

def midpoint : K[PairN] := single (1, 1) 1

def Side.main (i : Side) (x : K) : K[PairN] :=
  single (2 - i.power, i.power) (i.ratio x)

section
omit [NumberField K]

lemma midpoint_pow (n : ℕ) : midpoint ^ n = single (n, n) (1 : K) := by
  simp [midpoint, single_pow]

lemma midpoint_lin :
    midpoint = lin (1, 0) * lin ((0 : K), -1) := by
  simp [midpoint, lin_eq, single_neg]

lemma Side.main_dvd (i : Side) {x : K} (hx : x ≠ 0) :
    lin (1, x) ∣ midpoint - i.main x := by
  cases i with
  | left =>
    exact ⟨single (1, 0) 1, by simp [main, power, ratio, midpoint, lin_eq, sub_mul]⟩
  | right =>
    exact ⟨-single (0, 1) x⁻¹, by simp [main, power, ratio, midpoint, lin_eq, sub_mul, hx]⟩


def midF (s : Scale) (d : ℝ) (i : s.ι) : K[PairN] := midpoint ^ wid s i d

def altF (s : Scale) (w : Side) (x : K) (d : ℝ) (i : s.ι) : K[PairN] :=
  clip midpoint (w.main x) (wid s i d) (wid s i 2)

end

variable {s : Scale} {x : K} {d a b : ℝ}

section
omit [NumberField K]

lemma mid_alt_agree (w : Side) (hx : x ≠ 0) (i : s.ι) :
    lin (1, x) ^ wid s i 2 ∣ midF s d i - altF s w x d i :=
  clip_agree (w.main_dvd hx) ..

lemma mid_code (hd : 0 ≤ d) (hb : a - 2 * d = b) :
    Codes (seg s a) (seg s b) (slideM s a b (midF (K := K) s d)) (midF s d) := by
  refine slide_code (by positivity) hb ?_
  filter_upwards [wid_add s hd hd] with i he
  rw [midF, midpoint_pow, two_mul, he]
  exact .single rfl _

lemma alt_code (w : Side) (hd : 0 ≤ d) (hb : a - 2 * d = b) :
    Codes (seg s a) (seg s b) (slideM s a b (altF s w x d)) (altF s w x d) := by
  refine slide_code (by positivity) hb ?_
  filter_upwards [wid_add s hd hd] with i he
  rw [altF, two_mul, he, ← two_mul]
  exact clip_degree (.single rfl _) (.single (by cases w <;> rfl) _) _ _


lemma mid_reach (hd : 0 ≤ d) (r : ℝ) :
    Reach (slideM s a b (midF (K := K) s d)) (mark s a r) (mark s b r) (r * d) := by
  refine slide_reach _ ((wid_tends s hd).const_mul _) (.of_forall fun i => ?_)
  rw [midF, midpoint_pow]
  exact On.single le_rfl

lemma alt_reach (w : Side) (hd : 0 ≤ d) (r : ℝ) :
    Reach (slideM s a b (altF s w x d)) (mark s a r) (mark s b r)
      (r * (w.power * d) + |r| * 4) := by
  refine slide_near (fun i => w.power * wid s i d) (fun i => 2 * wid s i 2) ?_ ?_ ?_ _
  · simp only [Nat.cast_mul, mul_div_assoc]
    exact (wid_tends s hd).const_mul _
  · simp only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
    convert (wid_tends s (show (0 : ℝ) ≤ 2 by norm_num)).const_mul 2 using 1
    norm_num
  · refine .of_forall fun i => clip_support (by cases w <;> decide)
      (.single (by decide)) (.single rfl) _ _

end

lemma paid_mid :
    Paid (slideM s a b (midF (K := K) s d)) 0 := by
  refine paid_one rfl ?_
  intro v i j k
  have : PolyBound v.abv (midF s d i) 1 := by
    rw [midF, midpoint_pow]
    exact .single _ (by simp)
  exact this.cut j k


def altBill (w : Side) (x : K) (d : ℝ) (v : Place K) :=
  d * (w.bill v x + archFee 1 v) + 2 * (|w.bill v x| + archFee 1 v)

lemma paid_alt (w : Side) (hx : x ≠ 0) (hd : 0 ≤ d) :
    Paid (slideM s a b (altF s w x d)) (altBill w x d) := by
  have hn : w.ratio x ≠ 0 := by cases w <;> simp [Side.ratio, hx]
  have hfin : ∀ᶠ v : Place K in cofinite, w.bill v x = 0 ∧ archFee 1 v = 0 :=
    ((Place.eventually_abv_eq_one hn).mono fun v hv => by rw [Side.bill, hv, log_one]).and
      (archFee_finite _)
  have hg (v : Place K) (i : s.ι) : PolyBound v.abv (altF s w x d i)
      (exp (wid s i d * (w.bill v x + archFee 1 v) +
        wid s i 2 * (|w.bill v x| + archFee 1 v))) := by
    refine clip_height (.single _ (by simp)) (.single _ ?_) _ _
    rw [Side.bill, exp_log (v.abv.pos hn)]
  refine ⟨rfl, hfin.mono fun v hv => by simp [altBill, hv.1, hv.2], ?_, ?_⟩
  · filter_upwards [hfin] with v hv i j k
    apply ((hg v i).mono (by simp [hv.1, hv.2])).cut
  · intro v t ht
    unfold altBill at ht
    filter_upwards [(((wid_tends s hd).mul_const _).add
      ((wid_tends s (show (0:ℝ) ≤ 2 by norm_num)).mul_const _)).eventually
        (gt_mem_nhds ht)] with i hi j k
    apply ((hg v i).cut j k).trans
    have hpos : (0 : ℝ) < s.K i := by exact_mod_cast s.K_pos i
    rw [exp_le_exp, ← div_le_iff₀ hpos, add_div, mul_div_right_comm, mul_div_right_comm
      (wid s i 2 : ℝ)]
    exact hi.le

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
/-!
# Testing on a fixed jet

Window projection to a nearer end has same values on jets; projection
injective when both endpoints avoided. Also the transverse local
Frobenius test used to count fixed conjugates.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open OC Filter AddMonoidAlgebra
open scoped Ac

variable {s : Scale} {R : Type} [CommRing R] {x : R} {a t d : ℝ}

lemma lin_infty : lin ((0 : R), -1) = vars.1 := by simp [lin_eq, single_neg, vars]

lemma lin_affine (x : R) : lin (1, x) = vars.2 - cst x * vars.1 := by
  simp [lin_eq, cst_apply, vars]

/-- Through the jet relation a multiplier testing a unit gives transversality. -/
lemma transverse_power {I : Ideal R} {F z c l : R} {k m n : ℕ}
    (h : l ∣ c * z ^ k - F) (hc : IsUnit c) (hx : l ^ m ∈ I) (hy : F ^ n ∈ I) :
    z ^ (k * (m + n)) ∈ I := by
  obtain ⟨q, hq⟩ := h
  have h₁ : (c * z ^ k - F)^m ∈ I := by
    rw [hq, mul_pow]
    exact I.mul_mem_right _ hx
  have h₂ : (c * z ^ k) ^ (m+n) ∈ I := by
    simpa using I.add_pow_mem_of_pow_mem_of_le (k := m+n) h₁ hy (by omega)
  rw [mul_pow, ← pow_mul] at h₂
  exact (I.unit_mul_mem_iff_mem (hc.pow _)).mp h₂


lemma Lab.transverse_power {L : Type} [Preorder L] [Bot L]
    {P : Lab (line s a) R L} {U : L} {k : ℕ} {F : R[PairN]} {c : R}
    (h : lin (1, x) ∣ cst c * vars.1 ^ k - F) (hc : IsUnit c)
    (ht : 0 ≤ t) (hd : 0 ≤ d) (he : t + k * (t + d) ≤ a)
    (hjet : P.Sees U (seg s a) (bar s vars (pairMap cst (1, x)) t))
    (hf : P.Sees U (seg s a) (fun i => F ^ wid s i d)) :
    U ≤ ⊥ := by
  have hn : 0 ≤ (k : ℝ) * (t + d) := by positivity
  refine Lab.Sees.transverse (y := (0, -1)) hjet ?_ (by simp [detB]) ht hn he
  filter_upwards [hjet, hf, (P.fst U).eventually (wid_mul_nat s (add_nonneg ht hd) k),
    (P.fst U).eventually (wid_add s ht hd)] with p hx hy hk e
  rw [bar, hk, e, ← lin, lin_infty]
  exact Toric.transverse_power h (hc.map _) hx hy

lemma phi_congr (q : ℕ) :
    lin (1, x) ∣ cst (x - x^q) * vars.1^(q+1) - phi q := by
  rw [lin_affine, map_sub, map_pow, phi, detB, Prod.pow_fst, Prod.pow_snd, pow_succ]
  obtain ⟨r, hr⟩ := sub_dvd_pow_sub_pow vars.2 (cst x * vars.1) q
  rw [mul_pow] at hr
  refine ⟨r * vars.1 - vars.1 ^ q, ?_⟩
  linear_combination vars.1 * hr


namespace Screen

variable {C : Ac} [Abel C]

lemma phi_bad (P : Screen s R C) {q : ℕ} {b : ℝ}
    (ho : P.ok (phiM s a b q d)) (hc : IsUnit (x - x^q))
    (ht : 0 ≤ t) (hd : 0 ≤ d) (he : t + ((q + 1 : ℕ) : ℝ) * (t + d) ≤ a)
    (hb : a - ((q + 1 : ℕ) : ℝ) * d = b) :
    P.jet a (1, x) t ⊓ (P.mp (bin s a) (bin s b) (phiM s a b q d)).ker = ⊥ :=
  bot_unique <| Lab.transverse_power (phi_congr q) hc ht hd he
    ((P.jet_test ..).mp inf_le_left)
    (((P.test (bin s a) (bin s b) ho).test (phi_code hd hb)).mp inf_le_right)

variable {K : Type} [Field K] (P : Screen s K C) {y : K} {b : ℝ}

lemma midpoint_congr :
    lin (1, y) ∣ cst y * vars.1^2 - midpoint := by
  have h : (midpoint : K[PairN]) = vars.2 * vars.1 := by simp [midpoint, vars]
  rw [lin_affine, h]
  exact ⟨-vars.1, by ring⟩

lemma mid_good
    (ho : P.ok (slideM s a b (midF s d))) (hy : y ≠ 0)
    (hd : 0 ≤ d) (he : 2 + 2 * (2 + d) ≤ a)
    (hb : a - 2 * d = b) :
    P.jet a (1, y) 2 ⊓
      (P.mp (bin s a) (bin s b) (slideM s a b (midF s d))).ker = ⊥ := by
  apply bot_unique
  exact Lab.transverse_power midpoint_congr (isUnit_iff_ne_zero.mpr hy) (t := 2) (by norm_num)
    hd (by simpa) ((P.jet_test ..).mp inf_le_left)
    (((P.test (bin s a) (bin s b) ho).test (mid_code hd hb)).mp inf_le_right)

lemma mid_agrees {w : Side}
    (ho : P.ok (slideM s a b (midF s d)))
    (ho' : P.ok (slideM s a b (altF s w y d))) (hy : y ≠ 0) :
    P.jet a (1, y) 2 ≤
      (P.mp (bin s a) (bin s b) (slideM s a b (midF s d)) -
       P.mp (bin s a) (bin s b) (slideM s a b (altF s w y d))).ker := by
  rw [sub_eq_add_neg, ← P.neg _ _ ho', ← P.add _ _ ho (P.admission.neg ho')]
  apply ((P.test _ _ (P.admission.add ho (P.admission.neg ho'))) _).mpr
  have h := ((P.jet_test (P.jet a (1, y) 2) (1, y) 2).mp le_rfl).dvd
    (.of_forall (mid_alt_agree (d := d) w hy))
  filter_upwards [h] with p hp j
  have h' := kills_rows hp (win (wid s p.i b)) j
  change cutM _ _ (_ - _) _ ∈ _ at h'
  rw [show cutM _ _ (_ - _) = _ from map_sub (cutML ..) _ _] at h'
  rw [sub_eq_add_neg] at h'
  exact h'

end Screen

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric

