module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Cast
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.After
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integrals on a pin band

Temperatures vary proportionally to unfolded exponential frequency.
We use both the mass and second power integral.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pin

open Digit FieldSetup _root_.MeasureTheory Set Real

variable (J : Pin) (p : Nat.Primes)

def shift (v : ℝ) := after p (log J.lo) v

lemma step_shift : StepOn (J.shift p) (slit p) :=
  step_after ..

def phase (v : ℝ) := v + J.shift p v * logP p

def On (v : ℝ) := J.Active p v (J.shift p v)

open Classical in
def pitch (v : ℝ) : ℝ := if J.On p v then exp (J.phase p v) else 0

variable {J p}

lemma pitch_on {v} (h : J.On p v) : J.pitch p v = exp (J.phase p v) := ite_eq_left h

lemma pitch_off {v} (h : ¬ J.On p v) : J.pitch p v = 0 := ite_eq_right h

lemma exp_move (p : Nat.Primes) (v : ℝ) (k : ℤ) :
    exp (v + k * logP p) = exp v * (p : ℝ)^k := by
  rw [exp_add,mul_comm _ (logP p),exp_mul,exp_logP,rpow_intCast]

lemma step_on (op : J.Open) (p : Nat.Primes) : StepOn (J.On p) (slit p) := by
  have h : J.On p = fun v => J.shift p v < after p (log J.hi) v := by
    ext v
    rw [lt_after]
    exact (and_iff_right
      ((log_lt_iff_lt_exp op.lo_pos).mp (after_lt ..))).trans
        (le_log_iff_exp_le op.hi_pos).symm
  rw [h]; exact (step_shift ..).map₂ (step_after ..) (· < ·)

lemma step_select {α β : Type*} {s : Set ℝ} {f : ℝ → α} {g : α → ℝ → β}
    (hf : StepOn f s) (hg : ∀ i, StepOn (g i) s) :
    StepOn (fun v => g (f v) v) s := by
  have := hf.finite_image.fintype
  have h : StepOn (fun v (i : f '' s) => g i v) s := StepOn.pi (fun _ => hg _)
  refine (hf.pair h).of_fiber (fun x hx y _ he => ?_)
  rcases Prod.mk.inj he with ⟨h1,h2⟩
  exact (congrFun h2 ⟨_,mem_image_of_mem f hx⟩).trans (congrArg (g · y) h1)

private lemma short_log (op : J.Open) (hs : J.hi ≤ J.lo * p) :
    log J.hi ≤ log J.lo + logP p := by
  rw [← log_mul op.lo_pos.ne' (by exact_mod_cast p.property.ne_zero)]
  exact log_le_log op.hi_pos hs

lemma Active.shift {v k} (ha : J.Active p v k) (op : J.Open)
    (hs : J.hi ≤ J.lo * p) :
    J.shift p v = k :=
  (after_eq _).mpr ⟨(log_lt_iff_lt_exp op.lo_pos).mpr ha.1,
    ((le_log_iff_exp_le op.hi_pos).mpr ha.2).trans (short_log op hs)⟩

lemma pitch_periodic (J : Pin) (p : Nat.Primes) :
    Function.Periodic (J.pitch p) (logP p) := by
  intro v
  have e : J.phase p (v+logP p) = J.phase p v := by
    have h := after_turn' p.1 (log J.lo) v 1
    rw [Int.cast_one,one_mul] at h
    rw [phase,shift,h,phase,shift,Int.cast_sub,Int.cast_one]
    ring
  unfold pitch
  have h : J.On p (v+logP p) ↔ J.On p v :=
    show exp (J.phase p (v+logP p)) ∈ Ioc J.lo J.hi ↔ _ by rw [e]; rfl
  rw [e]
  split <;> rename_i hh
  · rw [ite_eq_left (h.mp hh)]
  · rw [ite_eq_right (mt h.mpr hh)]

private lemma totals (op : J.Open) (hs : J.hi ≤ J.lo * p)
    (f : ℝ → ℝ) (fz : f 0 = 0) (fc : Continuous f) :
    Totals p (fun v => f (J.pitch p v))
      (∫ v in log J.lo..log J.hi, f (exp v)) := by
  let lo := log J.lo
  let hi := log J.hi
  have h : EqOn (fun v => f (J.pitch p v))
      ((Ioc lo hi).indicator fun v => f (exp v)) (Ioc lo (lo+logP p)) := by
    intro v hv
    have h0 : J.shift p v = 0 := (after_eq _).mpr (by simpa)
    have h1 : J.On p v ↔ v ∈ Ioc lo hi := by
      rw [On,h0,Active,Int.cast_zero,zero_mul,add_zero]
      exact and_congr (log_lt_iff_lt_exp op.lo_pos).symm
        (le_log_iff_exp_le op.hi_pos).symm
    by_cases h2 : J.On p v
    · simp [pitch_on h2, h1.mp h2, phase, h0]
    · simp [pitch_off h2, mt h1.mpr h2, fz]
  have hp := (J.pitch_periodic p).comp f
  change Function.Periodic (fun v => f (J.pitch p v)) _ at hp
  have hle (x) : x ≤ x + logP p := le_add_of_nonneg_right (logP_pos p).le
  constructor
  · have hi : IntegrableOn (fun v => f (exp v)) (Ioc lo (lo+logP p)) :=
      (fc.comp continuous_exp).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    exact (hp.intervalIntegrable (logP_pos p).ne'
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hle lo)).mpr
        ((hi.indicator measurableSet_Ioc).congr_fun h.symm measurableSet_Ioc)) _ _).1
  · have eq := hp.intervalIntegral_add_eq (-logP p) lo
    rw [intervalIntegral.integral_of_le (hle _), neg_add_cancel,
      intervalIntegral.integral_of_le (hle _),
      setIntegral_congr_fun measurableSet_Ioc h,
      setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc_right (short_log op hs))] at eq
    rw [intervalIntegral.integral_of_le (log_le_log op.lo_pos op.lt.le)]
    exact eq

lemma totals_pitch (op : J.Open) (hs : J.hi ≤ J.lo * p) :
    Totals p (J.pitch p) J.width := by
  have h := totals op hs (fun x => x) rfl continuous_id
  rw [integral_exp,exp_log op.hi_pos,exp_log op.lo_pos] at h
  exact h

lemma totals_pitch_sq (op : J.Open) (hs : J.hi ≤ J.lo * p) :
    Totals p (fun v => J.pitch p v ^ 2) J.power := by
  have eq (a b : ℝ) :
      (∫ v in a..b, exp v ^ 2) = exp b ^ 2 / 2 - exp a ^ 2 / 2 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => exp x ^ 2 / 2)
      (fun x _ => ?_) ((continuous_exp.pow 2).intervalIntegrable ..)
    convert! ((hasDerivAt_exp x).pow 2).div_const 2 using 1
    ring
  have h := totals op hs (fun x => x ^ 2) (by simp) (by fun_prop)
  rw [eq,exp_log op.hi_pos,exp_log op.lo_pos,← sub_div] at h
  exact h

end OAI.NumberTheory.Langlands.LatticeModifications.Pin
