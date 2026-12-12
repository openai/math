module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Axes
public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Transport
public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Substitution


namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights

open VolumeComparison Puiseux HahnSeries Arith Real
open scoped PowerSeries

public noncomputable section

variable {K : Type} [Field K]
  {v : Option Nat.Primes} {σ : K →+* completedAt v}

section Twitch

variable [CharZero K]

/-- Global rescaling of the slide variable to apply a unit translation
rather than a log-scale translation. -/
def twitch (r : ℕ+) : Puiseux Bool K →+* PowerSeries (Puiseux Bool K) :=
  (PowerSeries.rescale (single (-peg r) 1)).comp
    (slide r false).toRingHom

variable (r : ℕ+) (f : Puiseux Bool K)

lemma twitch_coeff (k) :
    PowerSeries.coeff k (twitch r f) =
      single (-pin r k) 1 * PowerSeries.coeff k (slide r false f) := by
  simp [twitch, single_pow, pin_eq_smul]

@[simp] lemma constantCoeff_twitch : PowerSeries.constantCoeff (twitch r f) = f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, twitch_coeff]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

-- Cf. rescale_C in PeriodRelations Adèle Detector Shift
private lemma rescale_c {R : Type} [CommRing R] (a x : R) :
    PowerSeries.rescale a (PowerSeries.C x) = PowerSeries.C x := by
  simpa only [zero_mul, PowerSeries.rescale_zero_apply,
    PowerSeries.constantCoeff_C] using PowerSeries.rescale_rescale (PowerSeries.C x) 0 a

lemma twitch_stationary (h : ∀ i ∈ f.support, i false = 0) :
    twitch r f = PowerSeries.C f := by
  simp [twitch, slide_stationary _ _ h, rescale_c]

lemma twitch_w : twitch r (w r : Puiseux Bool K) =
    PowerSeries.C (w r) + PowerSeries.X := by
  have hm : (w r : Puiseux Bool K) * single (-peg r) 1 = 1 := by
    simp [w, single_mul_single]
  have hc : slide r false (w r : Puiseux Bool K) = PowerSeries.C (w r) *
      (1 + PowerSeries.X) := by
    rw [w, slide_single,
      show (↑(peg r false) / ↑r.val : ℚ) = ↑(1 : ℕ) from by simp [peg],
      PowerSeries.binomialSeries_nat, pow_one]
  simp [twitch, hc, rescale_c, mul_add, ← mul_assoc]
  rw [← map_mul, hm, map_one, one_mul]

lemma twitch_ordinary (h : ∀ i ∈ f.support, 0 ≤ i false) (k : ℕ) :
    ∀ i ∈ (PowerSeries.coeff k (twitch 1 f)).support, 0 ≤ i false := by
  intro i hi
  change _ ≠ 0 at hi
  rw [twitch_coeff, coeff_single_mul, sub_neg_eq_add, one_mul, coeff_coeff_slide] at hi
  have hp := h _ (right_ne_zero_of_mul hi)
  simp only [Pi.add_apply, pin_z, PNat.one_coe, Nat.cast_one, one_mul, div_one] at hi hp
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hp
  by_contra! hf
  rw [hn, Int.cast_natCast, Ring.choose_natCast,
    Nat.choose_eq_zero_of_lt (by omega)] at hi
  simp at hi

lemma bill_twitch {a b : ℝ} {p : ℕ}
    (H : Bill (mesh r) v σ (fun _ => a) (pin r p) b f)
    (hw : wild v r ≤ a) (k : ℕ) :
    Bill (mesh r) v σ (fun _ => 2 * a) (pin r (k + p)) (b + a * p + 2 * a * k)
      (PowerSeries.coeff k (twitch r f)) := by
  have ai := (infinity_le_wild ..).trans hw
  have a0 := (infinity_nonneg _).trans ai
  rw [twitch_coeff, pin_add, ← zero_add (b + _ + _)]
  refine (bill_single ?_ ?_).mul ((H.slide false k rfl
    (fun _ => by dsimp; linarith) (by linarith)).mono_b ?_)
  · simp
  · simp
  · have r0 : 0 < (r.val : ℝ) := by positivity
    simp only [pin_z, Int.cast_mul, Int.cast_natCast,
      abs_of_nonneg (mul_nonneg r0.le (Nat.cast_nonneg p)),
      mesh, fuse_z, mul_div_assoc (infinity v), mul_div_cancel_left₀ _ r0.ne']
    gcongr

end Twitch

/-- Ordinary support condition for power-line substitutions; not
imposed at all when `cusp`. -/
@[expose] def Regular (cusp : Prop) (f : Puiseux Bool K) : Prop :=
  ¬ cusp → ∀ i ∈ f.support, 0 ≤ i false

/-- How to re-spell the variable. -/
structure Thread (r e : ℕ+) (cusp : Prop) (u : Polynomial K) where
  smooth : (¬ cusp) → r = 1
  op : Puiseux Bool K →+ Puiseux Bool K
  mul {f g} : Regular cusp f → Regular cusp g → op (f * g) = op f * op g
  stationary {f} : (∀ i ∈ f.support, i false = 0) → op f = f
  variable_w : op (w r) = curve e u
  freezes {f} : Regular cusp f → u = 0 → ∀ i ∈ (op f).support, i false = 0
  paid {v : Option Nat.Primes} {σ : K →+* completedAt v} {a b : ℝ} {p : ℕ} {f : Puiseux Bool K} :
    wild v e ≤ a → (∀ n, ‖σ (u.coeff n)‖ ≤ exp (a * n)) → Regular cusp f →
    Bill (mesh r) v σ (fun _ => 2 * a) (pin r p) b f →
    Bill (mesh e) v σ (fun _ => 20 * a) (pin e p) (b + 2 * a * p) (op f)

namespace Thread

variable [CharZero K] {r e : ℕ+} {cusp : Prop} {u : Polynomial K}
    (P : Thread r e cusp u) {f g : Puiseux Bool K}

def stroke (f : Puiseux Bool K) : PowerSeries (Puiseux Bool K) :=
  PowerSeries.mk fun k => P.op (PowerSeries.coeff k (twitch r f))

lemma stroke_coeff (f : Puiseux Bool K) (k) :
    PowerSeries.coeff k (P.stroke f) =
      P.op (PowerSeries.coeff k (twitch r f)) := PowerSeries.coeff_mk ..

lemma constantCoeff_stroke (f : Puiseux Bool K) :
    PowerSeries.constantCoeff (P.stroke f) = P.op f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, P.stroke_coeff,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_twitch]

lemma stroke_stationary (hf : ∀ i ∈ f.support, i false = 0) :
    P.stroke f = PowerSeries.C f := by
  ext k : 1
  rw [P.stroke_coeff, twitch_stationary _ _ hf, PowerSeries.coeff_C, apply_ite P.op,
    P.stationary hf, map_zero]

omit [CharZero K] in
lemma op_one : P.op 1 = 1 := by
  classical
  apply P.stationary
  intro i hi
  by_cases h : i = 0
  · subst i; rfl
  · simp [h] at hi

lemma stroke_w :
    P.stroke (w r) = PowerSeries.C (curve e u) + PowerSeries.X := by
  ext k : 1
  simp [P.stroke_coeff, twitch_w, PowerSeries.coeff_C, PowerSeries.coeff_X,
    apply_ite P.op, P.variable_w, P.op_one]

include P in
lemma regular_twitch (hf : Regular cusp f) (k) :
    Regular cusp (PowerSeries.coeff k (twitch r f)) := by
  intro nc
  rw [P.smooth nc]
  exact twitch_ordinary f (hf nc) k

lemma stroke_mul (hf : Regular cusp f) (hg : Regular cusp g) :
    P.stroke (f * g) = P.stroke f * P.stroke g := by
  ext k : 1
  simp only [PowerSeries.coeff_mul, P.stroke_coeff, map_mul, map_sum,
    P.mul (P.regular_twitch hf _) (P.regular_twitch hg _)]

lemma stroke_add (f g : Puiseux Bool K) :
    P.stroke (f + g) = P.stroke f + P.stroke g := by
  ext k : 1
  simp [P.stroke_coeff]

lemma stroke_zero : P.stroke 0 = 0 := by ext k : 1; simp [P.stroke_coeff]

lemma stroke_one : P.stroke 1 = 1 := by
  ext k : 1
  simp [P.stroke_coeff, PowerSeries.coeff_one, apply_ite P.op, P.op_one]

lemma rate {a b s z : ℝ} {p : ℕ} (hf : Regular cusp f)
    (H : Bill (mesh r) v σ (fun _ => a) (pin r p) b f)
    (hr : wild v r ≤ a) (he : wild v e ≤ a)
    (hu : ∀ n, ‖σ (u.coeff n)‖ ≤ exp (a * n)) (k : ℕ)
    (hs : 20 * a ≤ s) (hz : 0 ≤ z) (hz' : 20 * a ≤ z ∨ u = 0) :
    Bill (mesh e) v σ (fuse s z) (pin e (k + p)) (b + 25 * a * p + 25 * a * k)
      (PowerSeries.coeff k (P.stroke f)) := by
  rw [stroke_coeff]
  have ha := (wild_nonneg ..).trans he
  have B := P.paid he hu (P.regular_twitch hf k) (bill_twitch r f H hr k)
  refine B.discount fun i hi => ⟨B.support i hi, ?_⟩
  rw [depth_mesh, depth_mesh, fuse_s, fuse_z]
  have pos (j) : 0 ≤ (((i + pin e (k + p)) j : ℤ) : ℝ) :=
    Int.cast_nonneg (B.support i hi j)
  have A := mul_le_mul_of_nonneg_right hs (pos true)
  have kp := mul_nonneg ha (Nat.cast_nonneg k)
  have pp := mul_nonneg ha (Nat.cast_nonneg p)
  rw [Nat.cast_add]
  rcases hz' with hp | hp
  · linarith only [kp, pp, A, mul_le_mul_of_nonneg_right hp
      (div_nonneg (pos false) (Nat.cast_nonneg e.val))]
  · have eq : ((i + pin e (k + p)) false : ℝ) / e.val = (k : ℝ) + p := by
      simp [P.freezes (P.regular_twitch hf k) hp i hi, mul_div_cancel_left₀ _ (show
        (e.val : ℝ) ≠ 0 by positivity)]
    rw [eq]
    linarith only [kp, pp, A, mul_nonneg hz (add_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg p))]

end Thread

/-- Instructions: substitute root variable times factor.
Negative powers need factors only at a cusp. -/
structure Factors (r e : ℕ+) (cusp : Prop) (u : Polynomial K) where
  d : ℕ+
  prod : e.val = d.val * r.val
  smooth : (¬ cusp) → r = 1
  F : ℤ → Puiseux Bool K
  bot (n) : Aground (F n)
  unit : F 0 = 1
  sum {m n} : (¬ cusp → 0 ≤ m ∧ 0 ≤ n) → F (m + n) = F m * F n
  line : w e * F r.val = curve e u
  flat (n) : u = 0 → n ≠ 0 → F n = 0
  price {v : Option Nat.Primes} {σ : K →+* completedAt v} {a : ℝ} :
    wild v e ≤ a → (∀ n, ‖σ (u.coeff n)‖ ≤ exp (a * n)) → ∀ n : ℤ,
    Bill (mesh e) v σ (fun _ => 20 * a) 0 (2 * a * (|(n : ℝ)|/r.val)) (F n)

namespace Factors

variable {r e : ℕ+} {cusp : Prop} {u : Polynomial K} (X : Factors r e cusp u)

private def stretch (d : ℕ+) : (Bool → ℤ) →+ (Bool → ℤ) where
  toFun i := fuse (i true) (d.val * i false)
  map_zero' := by ext ⟨⟩ <;> simp
  map_add' i j := by ext ⟨⟩ <;> simp [mul_add]

private def load : Load Bool K where
  stretch := stretch X.d
  reflects i j := by
    change fuse _ _ ≤ fuse _ _ ↔ _
    simp [Pi.le_def]
  v i := X.F (i false)
  v_zero := X.unit
  aground i := X.bot _

private lemma stretch_peg : X.load.stretch (peg r) = peg e := by
  ext b
  cases b
  · exact (Int.natCast_mul _ _).symm.trans (congrArg (fun n : ℕ => (n : ℤ)) X.prod.symm)
  · rfl

private lemma stretch_pin (p : ℕ) :
    X.load.stretch (pin r p) = pin e p := by
  simp only [pin_eq_smul, map_nsmul, X.stretch_peg]

private lemma depth_stretch (h) (i) :
    depth (mesh e) h (X.load.stretch i) = depth (mesh r) h i := by
  simp [depth_mesh, X.prod, load, stretch, mul_div_mul_left _ _
    (show (X.d.val : ℝ) ≠ 0 by positivity)]

private lemma cost_gap {a : ℝ} (ha : 0 ≤ a) (b : ℝ) (p : ℕ) (i : Bool → ℤ)
    (hi : 0 ≤ i + pin r p) :
    2 * a * (|(i false : ℝ)|/r.val) ≤
      ((b + 2 * a * p)-b) + depth (mesh e) (fun _ => 20 * a)
        (X.load.stretch i + X.load.stretch (pin r p)) -
      depth (mesh r) (fun _ => 2 * a) (i + pin r p) := by
  rw [← map_add, depth_stretch, depth_mesh, depth_mesh]
  have r0 : 0 < (r.val : ℝ) := by positivity
  have hs (j) : 0 ≤ ((i + pin r p) j : ℝ) := Int.cast_nonneg (hi j)
  have hp := div_nonneg (hs false) r0.le
  have lt : |(i false : ℝ)| / r.val ≤ ((i + pin r p) false : ℝ) / r.val + p := by
    simp only [Pi.add_apply, pin_z, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_div,
      mul_div_cancel_left₀ _ r0.ne'] at hp ⊢
    rw [← abs_of_pos r0, ← abs_div, abs_of_pos r0]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  linarith only [mul_le_mul_of_nonneg_left lt ha, mul_nonneg ha hp, mul_nonneg ha (hs true)]

def thread : Thread r e cusp u where
  smooth := X.smooth
  op := ⟨⟨X.load.run, X.load.run_zero⟩, X.load.run_add⟩
  mul hf hg := X.load.run_mul (fun i hi j hj =>
    X.sum fun nc => ⟨hf nc i hi, hg nc j hj⟩)
  stationary hf := X.load.fixed fun i hi => by
    constructor
    · ext b
      cases b <;> simp [load, stretch, hf i hi]
    · simp [load, hf i hi, X.unit]
  variable_w := by
    change X.load.run _ = _
    rw [w, X.load.run_single, stretch_peg]
    exact X.line
  freezes _ hu j hj := by
    classical
    obtain ⟨i, -, k, hk, rfl⟩ := X.load.support_run hj
    change k ∈ (X.F (i false)).support at hk
    by_cases hi : i false = 0
    · rw [hi, X.unit] at hk
      have : k = 0 := by
        by_contra h
        simp [h] at hk
      simp [this, load, stretch, hi]
    · rw [X.flat _ hu hi] at hk
      simp at hk
  paid he hu _ H := by
    rw [← X.stretch_pin]
    exact X.load.bill H fun i hi => (X.price he hu _).mono_b
      (X.cost_gap ((wild_nonneg ..).trans he) _ _ _ (H.support i hi))

end Factors

open Polynomial (divX)

variable (e : ℕ+)

lemma based_w : Based (w e : Puiseux Bool K) :=
  based_single (by
    refine lt_of_le_of_ne ?_ ?_
    · rintro (_|_)
      · change (0 : ℤ) ≤ e.val; positivity
      · exact le_rfl
    · intro h
      exact (show (e.val : ℤ) ≠ 0 by positivity) (congrFun h false).symm)

lemma bill_w (a : ℝ) :
    Bill (mesh e) v σ (fun _ => a) 0 (-a) (w e) := by
  have pos := pin_nonneg e 1
  rw [pin_eq_smul, one_smul] at pos
  rw [← pow_one (w e), w_pow]
  exact bill_single (by simpa [pin_eq_smul]) (by simp)

lemma aground_curve (u : Polynomial K) : Aground (curve e u) := by
  rw [curve_sum]
  exact Finset.sum_induction _ _ (fun _ _ => Aground.add) aground_zero
    fun _ _ => aground_single (pin_nonneg _ _)

lemma curve_peel (u : Polynomial K) :
    curve e u = w e * curve e (divX u) + C (u.coeff 0) := by
  simpa only [map_add, map_mul, curve_X, curve_C] using
    congrArg (curve e) (Polynomial.X_mul_divX_add u).symm

lemma curve_peel₀ {u : Polynomial K} (h : u.coeff 0 = 0) :
    curve e u = w e * curve e (divX u) := by rw [curve_peel, h, map_zero, add_zero]

lemma bill_curve {u : Polynomial K} {a b : ℝ} (ha : infinity v ≤ a)
    (hu : ∀ n, ‖σ (u.coeff n)‖ ≤ exp (b + a * n)) :
    Bill (mesh e) v σ (fun _ => 20 * a) 0 (b + a) (curve e u) := by
  induction u using (InvImage.wf Polynomial.degree wellFounded_lt).induction generalizing b with
  | h u ih =>
    by_cases h : u = 0
    · rw [h, map_zero]
      exact bill_zero
    have g := ih (divX u) (Polynomial.degree_divX_lt h) (b := b + a) fun n => by
      rw [Polynomial.coeff_divX, show b + a + a * n = b + a * ((n + 1 : ℕ) : ℝ) by push_cast; ring]
      exact hu _
    have a0 := (infinity_nonneg _).trans ha
    have k := ((bill_w e _).mul g).mono_b (show _ ≤ b by linarith only [a0])
    rw [add_zero] at k
    rw [curve_peel]
    refine k.add (bill_C (b := b) (by simpa using hu 0)) ?_ ?_
    · intro hv
      rw [exp_add, ← mul_two]
      rw [hv, infinity_none] at ha
      exact mul_le_mul_of_nonneg_left (by linarith only [ha, add_one_le_exp a]) (exp_pos b).le
    · exact fun _ => by rw [max_self]; linarith only [a0]

/-- Ordinary center: pitch one, quotient by w. -/
private def plain {cusp : Prop} (nc : ¬ cusp) {u : Polynomial K} (hu : u.coeff 0 = 0) :
    Factors 1 e cusp u where
  d := e
  prod := by simp
  smooth _ := rfl
  F n := curve e (divX u) ^ n.natAbs
  bot n := (aground_curve _ _).pow _
  unit := by simp
  sum {m n} h := by
    rw [show (m + n).natAbs = m.natAbs + n.natAbs by have := h nc; omega, pow_add]
  line := by simpa using (curve_peel₀ e hu).symm
  flat n h hn := by
    rw [h]
    simp [hn]
  price {v σ a} he hu n := by
    have k : Bill (mesh e) v σ (fun _ => 20 * a) 0 (a + a) (curve e (divX u)) :=
      bill_curve e ((infinity_le_wild ..).trans he) fun t => by
        simpa only [Polynomial.coeff_divX, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
          add_comm] using hu (t + 1)
    rw [two_mul, mul_comm (a + a)]
    simpa using k.pow n.natAbs

private lemma unit_pow {U : (Puiseux Bool K)ˣ} {h : Bool → ℝ} {a : ℝ}
    (H : Bill (mesh e) v σ h 0 a ↑U)
    (G : Bill (mesh e) v σ h 0 a ↑U⁻¹) (n : ℤ) :
    Bill (mesh e) v σ h 0 (|(n : ℝ)| * a) ↑(U ^ n) := by
  rcases n with (n|n)
  · simpa using H.pow n
  · rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by rfl, Int.cast_neg, abs_neg,
      zpow_neg, zpow_natCast, ← inv_pow, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    simpa using G.pow (n + 1)

private def tail (u : Polynomial K) : Puiseux Bool K :=
  w e * curve e (divX (divX u))

private lemma based_tail (u : Polynomial K) : Based (tail e u) :=
  (based_w e).mul (aground_curve _ _)

private lemma bill_tail {u : Polynomial K} {a : ℝ} (he : wild v e ≤ a)
    (hu : ∀ n, ‖σ (u.coeff n)‖ ≤ exp (a * n)) :
    Bill (mesh e) v σ (fun _ => 20 * a) 0 (-10 * wild v e) (tail e u) := by
  rw [tail, ← zero_add (0 : Bool → ℤ)]
  refine ((bill_w e _).mul (bill_curve (b := 2 * a) e
    ((infinity_le_wild ..).trans he) ?_)).mono_b (by linarith only [he, wild_nonneg v e])
  intro n
  rw [Polynomial.coeff_divX, Polynomial.coeff_divX,
    show 2 * a + a * n = a * ((n + 1 + 1 : ℕ) : ℝ) by push_cast; ring]
  exact hu _

variable [CharZero K]

private def sharp {cusp : Prop} (c : cusp) {u : Polynomial K}
    (h0 : u.coeff 0 = 0) (h1 : u.coeff 1 = 1) :
    Factors e e cusp u where
  d := 1
  prod := by simp
  smooth nc := (nc c).elim
  F n := ↑(radical e (tail e u) ^ n)
  bot n := radical_aground _ _ _
  unit := by simp
  sum _ := by rw [zpow_add, Units.val_mul]
  line := by
    have key : curve e (divX u) = 1 + tail e u := by
      rw [curve_peel, Polynomial.coeff_divX, h1, map_one, tail, add_comm]
    rw [zpow_natCast, Units.val_pow_eq_pow_val, radical_pow (based_tail _ _),
      curve_peel₀ e h0, key]
  flat n h _ := False.elim (by simp [h] at h1)
  price {v σ a} he hu n := by
    have b := bill_tail e he hu
    have h := based_tail e u
    refine (unit_pow e (b.radical h) (b.radical_inv h) n).mono_b ?_
    rw [← mul_div_assoc, ← mul_div_assoc, mul_comm (2 * a)]
    have hi : infinity v ≤ 2 * a := by linarith only [he, infinity_le_wild v e, wild_nonneg v e]
    gcongr

lemma thread_exists {cusp : Prop} {r : ℕ+} {u : Polynomial K}
    (rs : ¬ cusp → r = 1) (rc : cusp → r = e)
    (h0 : u.coeff 0 = 0) (h1 : cusp → u.coeff 1 = 1) :
    Nonempty (Thread r e cusp u) := by
  by_cases h : cusp
  · rw [rc h]
    exact ⟨(sharp e h h0 (h1 h)).thread⟩
  · rw [rs h]
    exact ⟨(plain e h h0).thread⟩

end

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights
