module

public import OAI.NumberTheory.RankCircuits.Harp.Sample
public import OAI.NumberTheory.RankCircuits.Harp.Gleam
import OAI.NumberTheory.RankCircuits.Place.Complete

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp

open NSA Growth ScaleSeq EC Igneous Square

variable (E : Env)

/-- Small bad-place budget. -/
@[internal] def pebble : ℕˢ := depthN E ^ 100

@[scoped trop_trigger hnatCast]
theorem pebble_bound : (pebble E : ℝˢ) = (depthN E : ℝˢ)^100 := by
  unfold pebble; standardize; exact Nat.cast_pow ..

/-- Common bad-place budget for all notes (including tilt powers). -/
@[internal] def boulder : ℕˢ := (2^tiltEnd) * pebble E

@[scoped trop_trigger hnatCast]
theorem boulder_bound :
    (boulder E : ℝˢ) ≥ pebble E ∧ (boulder E : ℝˢ) ≺ tiltBudget * Q 1300 := by
  have h : (boulder E : ℝˢ) = 2^tiltEnd * pebble E := by
    unfold boulder; standardize; norm_cast
  rw [h]; trop [tiltEnd_bounds]

variable {E}

theorem Shielded.pow {n t} {u : Line E} (h : Shielded n t u) (k : ℕˢ) :
    Shielded (k*n) (k*t) (u^k) := by
  standardize with h
  intro p
  rw [Pi.pow_apply]
  exact (h p).pow _

theorem Blue.ward {t : Pick E} (h : Blue t) (p) :
    Ward E (pebble E) 0 (pickRead t p) := by
  standardize with h
  apply Job.ward_of_twoWay
  rw [Nat.cast_pow]; exact h p

theorem Blue.inv_ward {t : Pick E} (h : Blue t) (p) :
    Ward E (pebble E) 0 (pickRead t p)⁻¹ := by
  standardize with h
  apply Job.ward_of_twoWay
  rw [Nat.cast_pow,map_inv₀]; exact (h p).inv

theorem Blue.shield {t : Pick E} (h : Blue t) (u : Rod E) :
    Shielded (pebble E) 0 (probeLine u t) :=
  fun _ => by rw [probeLine,pluck_apply]; exact h.ward _

theorem Blue.shield_inv {t : Pick E} (h : Blue t) (u : Rod E) :
    Shielded (pebble E) 0 (probeLine u t)⁻¹ :=
  fun _ => by rw [NF.row_inv,probeLine,pluck_apply]; exact h.inv_ward _

theorem dew_ward (p : GridM E) : Ward E (pebble E) 0 (dew E p) := by
  have := placeAPI
  standardize
  refine Job.ward_of_clear _ ?_ (Job.drop_ne _ p) (Job.drop_test _ p)
  rw [Nat.cast_pow]; exact Job.drop_clear _ _

theorem shield_tilt (u : Rod E) : Shielded (pebble E) 0 (tiltLine u) :=
  fun _ => by rw [tiltLine,pluck_apply]; exact dew_ward _

theorem shield_note (a : Note E) : Shielded (boulder E) 0 (noteLine a) := by
  rcases note_cases a with ⟨u,s,rfl⟩ | ⟨u,i,rfl⟩
  · rw [noteLine_probe]
    refine ((basic_blue E s).shield u).mono ?_ le_rfl
    have h := (boulder_bound E).1
    standardize with h; exact_mod_cast h
  rw [noteLine_tilt]
  refine ((shield_tilt u).pow (checkPower i)).mono ?_ (by simp)
  standardize
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ i.isLt))

theorem clears_note (a : Note E) :
    NF.Clears (noteMat a) (tax E (boulder E)) (fare E (boulder E) 0) :=
  (shield_note a).billed.awake le_rfl

theorem price_note (a : Note E) :
    0 ≤ NF.price (noteMat a) ∧ NF.price (noteMat a) ≺ tiltBudget * Q 1300 := by
  trop [(clears_note a).price, NF.price_nonneg (noteMat a)]

end OAI.NumberTheory.RankCircuits.Harp
