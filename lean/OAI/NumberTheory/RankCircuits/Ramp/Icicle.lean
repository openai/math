module
-- OAI.NumberTheory.EllipticRank: trim for new geometry API.

public import OAI.NumberTheory.RankCircuits.Ramp.Accounts

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous
open Leaf
open scoped Rack
set_option synthInstance.maxSize 4096

variable {E : EC.Env} {n h : ℕˢ} {p : ℝˢ}

/-- Gaussian width, precision in twice-log units. -/
@[internal] def widthSD (n : ℕˢ) (p : ℝˢ) : ℝˢ := hexp (hlog n - p/2)

@[trop_trigger widthSD] theorem widthSD_pos (n : ℕˢ) (p : ℝˢ) :
    0 < widthSD n p := Log.pos _

theorem widthSD_log (n : ℕˢ) (p : ℝˢ) : hlog (widthSD n p) = hlog n - p/2 := Log.exp _

theorem places_pos (E : EC.Env) (h : ℕˢ) :
    0 < (places E h : ℝˢ) := by
  standardize; exact Nat.cast_pos.mpr (pow_pos E.ell.prop.pos _)

theorem places_log (E : EC.Env) (h : ℕˢ) :
    2*hlog (places E h) = h * bitMass E := by
  standardize; rw [Nat.cast_pow,Real.log_pow]; ring

@[internal] def lump (E : EC.Env) (h : ℕˢ) (p : ℝˢ) := places E (h-length E p)

theorem lump_dvd (e : n = places E h) : lump E h p ∣ n := by
  subst n; standardize
  exact pow_dvd_pow _ (Nat.sub_le ..)

theorem lump_log (e : n = places E h) (hp : p ≤ h * bitMass E) :
    hlog (lump E h p) = hlog n - length E p * bitMass E / 2 := by
  rw [lump,e]
  cash [places_log E h,places_log E (h-length E p),length_le E hp]

theorem lump_fit (e : n = places E h) (lo : 0 ≤ p) (hi : p ≤ h * bitMass E) :
    widthSD n p ≤ lump E h p ∧ (lump E h p : ℝˢ) ≤ U * widthSD n p := by
  have spec := length_spec E lo
  have ps : 0 < (lump E h p : ℝˢ) := places_pos ..
  constructor
  · rw [← Log.le (by trop) ps,widthSD_log,lump_log e hi]
    cash
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (show primeBase E ≤ U by trop) (by trop))
    rw [← Log.le ps (by trop),Log.mul (by trop) (by trop),widthSD_log,lump_log e hi,
      ← primeLog]
    cash [show bitMass E = 2*primeLog E by rfl]

@[trop_unfold] def Interior (E : EC.Env) (h : ℕˢ) (p : ℝˢ) :=
  2*W ≤ p ∧ p ≤ h * bitMass E - 2*W

theorem Interior.window (e : n = places E h) (ip : Interior E h p) :
    expU 1023 ≤ widthSD n p ∧ expU 1023 * widthSD n p ≤ n := by
  subst n
  rw [← Log.le (by trop) (by trop), ← Log.le (show 0 < expU 1023 * widthSD (places E h) p by trop)
      (places_pos _ _),Log.mul (by trop) (by trop),log_expU,widthSD_log]
  simp only [Nat.reduceAdd]
  change W ≤ _ ∧ W + _ ≤ _
  constructor <;> cash [ip.1,ip.2,places_log E h]

/-- Uniform lane with radix height and log bound. -/
structure Run [NeZero n] (x : Packet E ⟶ᵢ HZMod n) (h : ℕˢ) : Prop where
  span : n = places E h
  uniform : hUniform x
  log : hlog n ≤ Q 600

variable [NeZero n] {x : Packet E ⟶ᵢ HZMod n}

theorem Run.exp_uniform (r : Run x h) : hUniform (expand x h) :=
  expand_uniform r.span r.uniform

theorem Run.would (r : Run x h) (ip : Interior E h p) :
    hSame (crust x (lump E h p)) (face (expand x h) (wouldShow (notch E h p))) := by
  rw [hSame_iff,hFactors_iff,hFactors_iff,lump]
  simp only [expand_crust r.span (length_le E (show p ≤ h * bitMass E by trop))]
  have e (j : HFin h) : hval j < length E p ↔ 0 ≤ notch E h p j := by
    rw [lt_length,notch_val,sub_nonneg]
  simp only [e]
  standardize
  exact ⟨fun _ _ w j hj => congrFun w ⟨j,hj⟩,fun _ _ w => funext (fun j => w j j.prop)⟩

theorem would_cost (p : ℝˢ) (h : ℕˢ) :
    screenCost (LetterDigit E) (heated (notch E h p)) (maxHeat _) ≤ invoice E p h/2 := by
  rw [← price_invoice,← heated_split (notch E h p)]
  apply le_add_of_nonneg_left
  have w := info_nonneg (LetterDigit E)
  standardize with w
  rw [FMeasure.eval_count]
  exact Finset.sum_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) w)

end OAI.NumberTheory.RankCircuits.Ramp
