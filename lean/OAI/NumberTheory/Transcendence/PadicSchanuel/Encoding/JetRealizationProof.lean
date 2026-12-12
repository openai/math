module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Encoding.JetRealization
import OAI.NumberTheory.Transcendence.PadicSchanuel.Encoding.PolylogTruncation
import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.FlagNormBounds

/-!
# Realization of the prescribed jets

Use the finite polynomial encoding and the bounds on polylogarithm tails.
Choose a single encoding satisfying the scale budgets at every selected
endpoint.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Encoding

open OAI.Algebra Filter Polylogarithm Calibration MvPolynomial
open scoped MvPolynomialNorm

variable {I : Type} {n : ℕ}

/-! ## Asymptotic levers -/

section

variable {c : GrowthScale I} {f : I → ℝ} {d e b : ℝ}

lemma outgrown (hf : c.ExpRate f d) (he : d < e) (hb : 0 < b) :
    ∀ᶠ i in c.U, f i < Real.exp (b * c.k i ^ e) := by
  filter_upwards [(hf.size.div_const b).lt he] with i hi
  have l := (Real.log_lt_iff_lt_exp (by positivity)).mp ((div_lt_iff₀' hb).mp hi)
  exact ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)).trans_lt l

lemma enough_bits (hf : c.ExpRate f d) (he : d < e) :
    ∀ᶠ i in c.U, f i < 2 ^ ⌈c.k i ^ e⌉₊ := by
  have l := Real.log_pos one_lt_two
  filter_upwards [outgrown hf he l] with i hi
  refine hi.trans_le ?_
  rw [← Real.le_log_iff_exp_le (by positivity), Real.log_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) l.le

lemma attenuate (hf : c.Poly f) (hd : 0 ≤ d) (he : d < e) (hb : 0 < b) :
    ∀ᶠ i in c.U, ∀ x, b * c.k i ^ e ≤ x →
      f i * Real.exp (-x) ≤ Real.exp (-(c.k i ^ d)) := by
  have g := (hf.expRate.mono hd).mul ((c.kpow_rate d).expRate_exp hd)
  filter_upwards [outgrown g he hb] with i hi x hx
  have h := hi.le.trans (Real.exp_le_exp.mpr hx)
  rw [Real.exp_neg, Real.exp_neg, ← one_div (Real.exp (c.k i ^ d)),
    ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (Real.exp_pos _), one_mul]
  exact h

end

section Scale

variable (c : GrowthScale I)

lemma mild (i : I) : Mild (c.k i) c.a :=
  ⟨(c.one_lt_k i).le, c.a_pos.le, by linarith [c.a_lt]⟩

def lo := 1 - c.a / 4

lemma a_lt_lo : c.a < lo c := by unfold lo; linarith [c.a_lt]

lemma lo_pos : 0 < lo c := c.a_pos.trans (a_lt_lo c)

lemma scale {s} (hs : s ∈ c.interval) (i : I) :
    c.k i ^ lo c ≤ c.k i ^ s := c.kpow_mono i hs.1

lemma cutoff_rate : c.Rate (fun i => (cutoff (c.k i) c.a : ℝ)) c.a :=
  (c.kpow_rate _).ceil c.a_pos.le

lemma width_poly : c.Poly (fun i => width (c.k i) c.a) :=
  c.height_hasPowerOrder.rate.poly.mul (cutoff_rate c).poly

lemma room_poly (n : ℕ) : c.Poly (fun i => room n (c.k i) c.a) :=
  ((width_poly c).add (c.poly_const 1)).pow _

/-! ## The factorial digit -/

def spike (R : ℕ) (i : I) := crown R (cutoff (c.k i) c.a)

lemma spike_pos (R : ℕ) (i : I) : 0 < spike c R i :=
  pow_pos (Nat.factorial_pos _) _

lemma spike_rate (R : ℕ) : c.ExpRate (fun i => (spike c R i : ℝ)) c.a := by
  have h := (cutoff_rate c).poly.expRate.pow_rate (cutoff_rate c)
    (add_nonneg le_rfl c.a_pos.le)
  rw [zero_add] at h
  simp only [spike, crown, Nat.cast_pow]
  refine GrowthScale.ExpRate.pow (h.of_bound (.of_forall fun i => ?_)) c.a_pos.le R
  rw [Real.norm_natCast]
  exact_mod_cast Nat.factorial_le_pow _

lemma spike_log (R : ℕ) : c.Rate (fun i => Real.log (spike c R i)) (8*c.a) := by
  apply ((spike_rate c R).size.mono (by linarith [c.a_pos])).of_le
  refine .of_forall fun i => ?_
  have h := spike_pos c R i
  exact ⟨Real.log_nonneg (by exact_mod_cast h), Real.log_le_log (by positivity)
    ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))⟩

lemma gain_ok (n R : ℕ) :
    ∀ᶠ i in c.U, ∀ s ∈ c.interval,
      gain n R (spike c R i) ≤ Real.exp (3/4 * c.k i ^ s) := by
  have rate : c.ExpRate (fun i => gain n R (spike c R i)) c.a :=
    ((spike_rate c R).pow c.a_pos.le _).mul (c.expRate_const _ c.a_pos.le)
  filter_upwards [outgrown rate (a_lt_lo c) (by norm_num : (0:ℝ)<3/4)] with i hi s hs
  exact hi.le.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (scale c hs i) (by norm_num)))

/-! ## Slot budgets

In slots of status `e`, we use this ladder of exponents:

* expense: payload degree & log-size rate (prefix: 0; extra: 1−a/2)
* pitch: between expense and spanPower, and above a
  (prefix: 4a; extra: 1−2a/5). Governs bit budget.
* spanPower: exponent band on e.g. binary coordinate
  (prefix: 20a; extra: 1−a/3).

The price (raw seed norm budget) has ExpRate expense. Repeat
correction from a compressed tape costs only ExpRate a. So
the bit budget covers repeat correction (`funded`), while degree and
bit budget together comfortably fit within the band, and
more delicate coordinates (j, and c when extra) have room for fixed overhead (`stocked`).
Finally all polynomial tolls fit before the exponential
cutoffs governing the tail errors (`clear`).
-/

variable (e : Bool) (r R : ℕ)

def expense := if e then 1 - c.a / 2 else 0

lemma expense_nonneg : 0 ≤ expense c e := by unfold expense; split <;> linarith [c.a_lt]

lemma expense_lt : expense c e < pitch e c.a := by
  unfold expense pitch; split <;> linarith [c.a_pos]

lemma pitch_nonneg : 0 ≤ pitch e c.a := (expense_nonneg c e).trans (expense_lt c e).le

lemma pitch_lt : pitch e c.a < spanPower e c.a := by
  unfold pitch spanPower; split <;> linarith [c.a_pos]

def wheel (i : I) : EncodingParameters := ⟨c.k i, c.a, e, r, R⟩

local notation "w" => wheel c e r R

lemma bits_rate : c.Rate (fun i => ((w i).N : ℝ)) (pitch e c.a) :=
  (c.kpow_rate _).ceil (pitch_nonneg c e)

lemma fee_poly (n : ℕ) : c.Poly (fun i => (w i).fee n) := by
  have h := (bits_rate c e r R).poly
  exact (room_poly c n).mul (h.mul ((c.poly_const (R:ℝ)).mul
    ((c.poly_const ((3:ℝ)^R)).mul ((h.add (c.poly_const 1)).pow R))))

lemma bill_poly (n : ℕ) : c.Poly (fun i => (w i).bill n) :=
  (cutoff_rate c).poly.mul (fee_poly c e r R n)

lemma toll_poly (n : ℕ) : c.Poly (fun i => (w i).toll n) :=
  (bill_poly c e r R n).mul <|
    (c.poly_const ((r:ℝ) * ((r-1).factorial * 2))).mul <|
      ((c.poly_const 1).add ((c.poly_const (Fintype.card (ThetaLimit n) : ℝ)).mul (width_poly c))).pow r

lemma funded (n : ℕ) (hr : 0 < r) (hR : r ≤ R) :
    ∀ᶠ i in c.U, (w i).Funded n := by
  have hs := spike_rate c R
  have hc : c.ExpRate (fun i => integerDivisionNormBound R (spike c R i)) c.a :=
    hs.mul ((c.expRate_const (R:ℝ) c.a_pos.le).mul
      (((c.expRate_const 1 c.a_pos.le).add hs).pow c.a_pos.le R))
  have rate := ((fee_poly c e r R n).expRate.mono c.a_pos.le).mul
    (((cutoff_rate c).poly.expRate.mono c.a_pos.le).mul hc)
  have ha : c.a < pitch e c.a := by unfold pitch; split <;> linarith [c.a_lt, c.a_pos]
  exact (enough_bits rate ha).mono fun i hi => ⟨mild c i, hr, hR, hi⟩

variable {D : I → ℕ} {f : I → JetPolynomial n}

lemma stocked (hD : c.ExpRate (fun i => (D i : ℝ)) (1 - c.a / 2))
    (hf : JetPolynomialBounds c D e f) (hr : 0 < r) (hR : r ≤ R) :
    ∀ᶠ i in c.U, (w i).AdmissibleJetPolynomial (D i) (f i) := by
  have nn := expense_nonneg c e
  have de : c.ExpRate (fun i => ((w i).divisor (D i) : ℝ)) (expense c e) := by
    cases e
    · exact c.expRate_const (↑(1:ℕ):ℝ) nn
    · exact hD
  have price : c.ExpRate (fun i => (w i).price (D i) (f i)) (expense c e) := by
    have cost := hf.plot.size.norm
    have one := c.expRate_const (1:ℝ) nn
    let pre : ℝ := (↑(R.factorial / (r-1).factorial) : ℝ) * ‖selectorPolynomial R‖
    exact (c.expRate_const pre nn).mul
      ((one.add ((c.expRate_const (R:ℝ) nn).mul ((one.add de).pow nn R))).mul (de.mul cost))
  have width : c.Rate (fun i => (↑((f i).totalDegree + (selectorPolynomial R).totalDegree +
      2*(w i).N + 1) : ℝ)) (pitch e c.a) := by
    push_cast
    have pos := pitch_nonneg c e
    exact (((hf.plot.degree.mono (expense_lt c e).le).add_const _ pos).add
      ((bits_rate c e r R).const_mul 2)).add_const 1 pos
  have jp : 0 < 20 * c.a := by linarith [c.a_pos]
  have cp : 0 < c.a / 8 := by linarith [c.a_pos]
  filter_upwards [funded c e r R n hr hR, hf.clears, width.le (pitch_lt c e),
    (c.sub_const (R:ℝ)).le jp, (c.sub_const (1 + R : ℝ)).le cp,
    enough_bits price (expense_lt c e)] with i fund hint hw hj hc hp
  refine ⟨fund, ?_, hw, hj, hc, hp⟩
  obtain ⟨p, h⟩ := hint
  rw [Algebra.smul_def] at h
  refine ⟨p, ?_⟩
  cases e <;> exact h

lemma clear (n : ℕ) : ∀ᶠ i in c.U, ∀ s ∈ c.interval, (w i).Clear n s := by
  have k₁ := (c.sub_const (2 * Real.log 2)).le (lo_pos c)
  have pc := toll_poly c e r R n
  have k₂ := outgrown pc.expRate (lo_pos c) (by norm_num : (0:ℝ)<1/4)
  have d₀ : 0 ≤ 1 + c.a / 8 := by linarith [c.a_pos]
  have d : 1 + c.a / 8 < lo c + c.a := by unfold lo; linarith [c.a_pos]
  have k₃ := attenuate pc d₀ d (by norm_num : (0:ℝ)<1/2)
  filter_upwards [k₁, k₂, k₃] with i h₁ h₂ h₃ s hs
  have l := scale c hs i
  have dcy : decay (w i).k s 0 = Real.exp (-(c.k i ^ s / 2)) := by simp [decay, wheel]
  constructor
  · rw [dcy, Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) zero_lt_two,
      ← Real.log_le_iff_le_exp zero_lt_two]
    linarith only [h₁, l]
  · rw [dcy]
    change _ ≤ Real.exp (-(c.k i ^ s / 4))
    refine (mul_le_mul_of_nonneg_right h₂.le (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [l]
  · refine h₃ _ ?_
    rw [Real.rpow_add (c.k_pos i), ← mul_assoc, div_mul_eq_mul_div, one_mul]
    exact mul_le_mul (div_le_div_of_nonneg_right l (by norm_num))
      ((Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one))
      (c.kpow_pos _ _).le (div_nonneg (c.kpow_pos _ _).le (by norm_num))

end Scale

/-! ## Combining slots -/

open Classical in
def tape (g : EncodingParameters) (D : ℕ) (f : JetPolynomial n) : IntegerEncodingPolynomial n :=
  if h : g.AdmissibleJetPolynomial D f then h.transmit.choose else 0

lemma tape_transmits {g : EncodingParameters} {D : ℕ} {f : JetPolynomial n} (h : g.AdmissibleJetPolynomial D f) :
    g.RealizesTruncatedResponse D f (tape g D f) := by
  rw [tape, dite_eq_left h]
  exact h.transmit.choose_spec

section PolylogEncodingShape

variable (c : GrowthScale I) {h : ℕ} {sel : Fin h → Fin n} (d : PolylogEncodingShape h sel)

def spindle (i : I) (r : d.shape.In) :=
  wheel c (d.extra r) (d.shape.level r) d.R i

/-- ReturnDisk on a set of slots (prefix or full). -/
def code (i : I) (D : ℕ) (F : JetPolynomials d) (full : Bool) : d.shape.Code :=
  fun o r => if d.extra r ≤ full then tape (spindle c d i r) D (F o r) else 0

lemma code_first (i D F o r) :
    code c d i D F false o r = if d.extra r then 0 else code c d i D F true o r := by
  cases e : d.extra r <;> simp [code, e]

lemma code_pass (i D F full o r) :
    ∀ m ∈ (code c d i D F full o r).support, Pass (d.extra r) (c.k i) c.a m := by
  rw [code]
  split
  · by_cases h : (spindle c d i r).AdmissibleJetPolynomial D (F o r)
    · exact (tape_transmits h).pass
    · simp [tape, h]
  · simp

/-! ## Common polynomial cap -/

def bills (i : I) (r : d.shape.In) := (spindle c d i r).bill n

lemma code_cost (i D F full o r) :
    ‖code c d i D F full o r‖ ≤ ‖bills c d i‖ := by
  have nil : ‖(0 : IntegerEncodingPolynomial n)‖ ≤ ‖bills c d i‖ := by rw [norm_zero]; positivity
  rw [code]
  split
  · by_cases h : (spindle c d i r).AdmissibleJetPolynomial D (F o r)
    · exact (tape_transmits h).cost.trans ((le_abs_self _).trans (norm_le_pi_norm (bills c d i) r))
    · rw [tape, dite_eq_right h]
      exact nil
  · exact nil

def leash (i : I) := width (c.k i) c.a + room n (c.k i) c.a + ‖bills c d i‖

lemma code_cap (i D F full) : d.shape.CodeBounds (code c d i D F full) (leash c d i) := by
  have bound : ∀ m ∈ d.shape.support (code c d i D F full),
      ∀ q, (m q : ℝ) ≤ width (c.k i) c.a := by
    intro m hm
    obtain ⟨o, r, hs⟩ := d.shape.mem_support.mp hm
    exact (code_pass c d i D F full o r m hs).bound (mild c i)
  have hk := (c.k_pos i).le
  have hw := width_nonneg hk c.a
  have hr := room_nonneg n hk c.a
  refine ⟨(room_card hk bound).trans ?_, fun m hm q => (bound m hm q).trans ?_,
    fun o r m => ?_⟩
  · exact le_add_of_le_of_nonneg (le_add_of_nonneg_left hw) (norm_nonneg _)
  · exact le_add_of_le_of_nonneg (le_add_of_nonneg_right hr) (norm_nonneg _)
  · rw [← Int.norm_eq_abs]
    exact (norm_coeff_le _ _).trans ((code_cost ..).trans
      (le_add_of_nonneg_left (add_nonneg hw hr)))

lemma cap_growth :
    ∃ C : ℕ, ∀ᶠ i in c.U, ∀ D F full, d.shape.CodeBounds (code c d i D F full) (c.k i ^ C) := by
  have p : c.Poly (bills c d) := GrowthScale.poly_pi fun _ => bill_poly ..
  have g : c.Poly (leash c d) := ((width_poly c).add (room_poly c n)).add p.norm
  obtain ⟨δ, -, rate⟩ := g.rate
  obtain ⟨C, hC⟩ := exists_nat_gt δ
  exact ⟨C, (rate.le hC).mono fun i hi D F full =>
    (code_cap c d i D F full).mono (by simpa only [Real.rpow_natCast] using hi)⟩

/-! ## Playback on sets of slots

`SlotwiseJetRealization` collects the conditions under which we play back the
tapes. Part of it is a Lipschitz bound (Transfer), letting us
pass from the fine precision on lifts to the official program
precision on flags, still super-exponential in k.
-/

def depth (i : I) := c.k i ^ (1 + c.a / 16)

lemma depth_le (i) : fine (c.k i) c.a ≤ Real.exp (-(depth c i)) :=
  Real.exp_le_exp.mpr (neg_le_neg (c.kpow_mono i (by linarith [c.a_pos])))

def Transfer (i : I) : Prop :=
  ∀ {ℓ : ThetaLimit n → ℂ}, (∀ q, ‖ℓ q‖ ≤ c.k i ^ 2) →
    ∀ {a b : d.shape.Code},
    (∀ o r m, dist ((d.shape.lifts a ℓ o r).coeff m) ((d.shape.lifts b ℓ o r).coeff m) ≤
      fine (c.k i) c.a) →
    d.shape.Close (depth c i) (d.shape.flag a ℓ) (d.shape.flag b ℓ)

lemma transfer : ∀ᶠ i in c.U, Transfer c d i := by
  obtain ⟨C, hC⟩ := d.shape.lip_model
  have hd : 0 ≤ 1 + c.a / 16 := by linarith [c.a_pos]
  have he : 1 + c.a / 16 < 1 + c.a / 8 := by linarith [c.a_pos]
  filter_upwards [attenuate ((c.height_hasPowerOrder.rate.poly.pow 2).pow C) hd he one_pos] with i hi
  intro ℓ hℓ a b hab j k
  have hk : 2 ≤ c.k i ^ 2 := by nlinarith only [c.k_large i]
  have hℓ' : ‖ℓ‖ ≤ c.k i ^ 2 := (pi_norm_le_iff_of_nonneg (sq_nonneg _)).mpr hℓ
  exact (hC _ hk (fine_nonneg ..) hℓ' hab j k).trans (hi _ (one_mul _).le)

structure SlotwiseJetRealization (i : I) (s : ℝ) (X : TorusCenters n) (F : JetPolynomials d) : Prop where
  transfer : Transfer c d i
  exists_regularSplit : X.RegularSplit (c.k i) c.a s
  D_pos : 0 < X.D
  J : X.J = spike c d.R i
  gain : gain n d.R X.J ≤ Real.exp (3/4 * c.k i ^ s)
  stocked (o r) : (spindle c d i r).AdmissibleJetPolynomial X.D (F o r)
  clear (r) : (spindle c d i r).Clear n s

variable {c d} {i : I} {s : ℝ} {X : TorusCenters n} {F : JetPolynomials d}

namespace SlotwiseJetRealization

lemma silence (r : ℕ) (ℓ : ThetaLimit n → ℂ) : Polylogarithm.lift r 0 ℓ = 0 := by simp [Polylogarithm.lift, qLift]

lemma heard (h : SlotwiseJetRealization c d i s X F) {arc full : Bool} (go : full ≤ arc)
    (v w o r) (on : Bool)
    (key : on = if d.extra r ≤ full then setting (d.extra r) v w else false) :
    (spindle c d i r).ApproximateJetRealization s (F o r) (X.q arc v w) on
      (d.shape.lifts (code c d i X.D F full) (X.ℓ arc v w) o r) := by
  rw [key, Shape.lifts, code]
  split
  · rename_i e
    exact (tape_transmits (h.stocked o r)).heard (h.stocked o r).toFunded
      (h.clear r) h.exists_regularSplit h.J h.D_pos (e.trans go) v w
  · rw [silence]
    exact EncodingParameters.heard_zero ..

lemma effect (h : SlotwiseJetRealization c d i s X F) (arc) :
    JetErrorBound (c.k i) c.a s d
      (d.shape.lifts (code c d i X.D F arc) (X.ℓ arc true arc))
      (X.q arc true arc) arc F := by
  have jp : 0 < X.J := h.J.trans_gt (spike_pos ..)
  have ears (o r) := h.heard (le_refl arc) true arc o r (decide (d.extra r ≤ arc))
    (by cases d.extra r <;> cases arc <;> rfl)
  refine ⟨amp_small _ h.exists_regularSplit h.gain _ _ _, amp_lower _ h.exists_regularSplit (c.k_pos i).le jp ..,
    fun o r m => (ears o r).peak m, fun o r m hm => ?_⟩
  simpa only [decide_eq_true_eq] using! ((ears o r).error m hm).trans (depth_le c i)

lemma junction (h : SlotwiseJetRealization c d i s X F) :
    TransitionBounds d (code c d i X.D F) (depth c i) X := by
  have coeff_at_zero (m : d.shape.Q →₀ ℕ) :
      coeff m (0 : MvPolynomial d.shape.Q ℂ) = 0 := rfl
  constructor
  · intro arc
    refine h.transfer (h.exists_regularSplit.small _ _ _) (fun o r m => ?_)
    rw [Shape.lifts_zero, Pi.zero_apply, Pi.zero_apply, coeff_at_zero, dist_zero_left]
    exact (h.heard (Bool.false_le arc) false false o r false
      (by cases d.extra r <;> rfl)).mute rfl m
  · refine h.transfer (h.exists_regularSplit.small _ _ _) (fun o r m => ?_)
    rw [Shape.lifts, code_first]
    split
    · rename_i hr
      rw [silence, coeff_at_zero, dist_zero_left]
      exact (h.heard (le_refl true) true false o r false (by rw [hr]; rfl)).mute rfl m
    · rw [Shape.lifts, dist_self]
      exact fine_nonneg ..

end SlotwiseJetRealization

end PolylogEncodingShape

/-! ## FlagConstruction -/

public theorem JetRealization.holds : JetRealization := by
  intro I p n L _ c z t tc P B d F cost
  let preset : Preset B := ⟨spike c d.R, spike_pos c d.R, spike_log c d.R⟩
  have aud : ∀ᶠ i in c.U, ∀ s ∈ c.interval, ∀ σ u y,
      let X := preset.torusCenters i σ u y
      X.RegularSplit (c.k i) c.a s → SlotwiseJetRealization c d i s X (F i) := by
    have denom : c.ExpRate (fun i => (B.D i : ℝ)) (1 - c.a / 2) := by
      refine GrowthScale.expRate_of_exp (expense_nonneg c true) B.D_log (.of_forall fun i => ?_)
      rw [Real.norm_natCast, Real.exp_log (Nat.cast_pos.mpr (B.D_pos i))]
    have stocks : ∀ᶠ i in c.U, ∀ o r, (spindle c d i r).AdmissibleJetPolynomial (B.D i) (F i o r) :=
      eventually_all.mpr fun o => eventually_all.mpr fun r =>
        stocked _ _ _ _ denom (cost o r) (d.shape.level_pos r) (d.shape.level_le r)
    have skies : ∀ᶠ i in c.U, ∀ r, ∀ s ∈ c.interval, (spindle c d i r).Clear n s :=
      eventually_all.mpr fun _ => clear ..
    filter_upwards [transfer c d, gain_ok c n d.R, stocks, skies]
      with i tr gn st sk s hs σ u y X hb
    exact ⟨tr, hb, B.D_pos i, rfl, gn s hs, st, fun r => sk r s hs⟩
  let program : TwoStageEncoding B d := {
    preset := preset
    code := fun i => code c d i (B.D i) (F i)
    first := fun _ _ _ => code_first ..
    exp_ok := fun i full o r m h => (code_pass c d i (B.D i) (F i) full o r m h).ok
    cap := by
      obtain ⟨C, hC⟩ := cap_growth c d
      exact ⟨C, hC.mono fun i hi => hi (B.D i) (F i)⟩
    junction := aud.mono fun _ hi s hs σ u y hb => (hi s hs σ u y hb).junction
  }
  refine ⟨program, aud.mono fun i hi s hs σ u y => ?_⟩
  intro X hb
  exact (hi s hs σ u y hb).effect

end OAI.NumberTheory.Transcendence.PadicSchanuel.Encoding
