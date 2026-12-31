module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Tooth
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Take

/-!
# Scalar purity through arbitrary shallow physical temperature

Wind index formula gives uniform depth through which the calibrated
amplitude is a rational power (integral `p`-power in the group). The
temperature may be larger if tag onsets are early or late; the condition
is panelwise.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Digit Real

variable {p : Nat.Primes}

lemma exp_after (r u : ℝ) :
    exp (r-u) ≤ (p.val : ℝ) ^ after p r u := by
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  rw [← log_le_log_iff (by positivity) (by positivity), log_exp, log_zpow]
  have h := after_lt p r u
  unfold logP at h
  linarith

namespace Coil

local notation "R" => FrameC p

lemma load_pure {r a : ℝ} (hr : a ≤ r)
    {T : ℝ} (ht : 0 < T)
    {z : Rˣ} (hz : Mist z (T * exp (-a))) (u : ℝ) :
    near (T * exp (-u)) (load z (after p r u)) ((pTag p).z ^ after p r u) := by
  refine near_mono (load_near hz (by positivity) _) ?_
  calc
    _ = exp (a-u) * (T * exp (-a)) := by
      rw [mul_left_comm, ← exp_add]; congr 2; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((exp_le_exp.mpr (sub_le_sub_right hr _)).trans (exp_after _ _)) (by positivity)

lemma near_prod_zpow {ι : Type} {d : ℝ} {f : ι → Rˣ} {g : ι → ℤ}
    {a : Rˣ} (ha : ∀ i, near d (f i) (a ^ g i)) (s : Finset ι) :
    near d (∏ i ∈ s, f i) (a ^ ∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, zpow_zero]; exact (near _).refl _
  | insert _ _ h ih =>
    rw [Finset.prod_insert h, Finset.sum_insert h, zpow_add]
    exact (near _).mul (ha _) ih

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {a : S.QuakeShape} {s : Bool} {d : S.Dial}

/-- Tag shallowness sufficient for purity at temperature T. -/
structure Vapor (d : S.Dial) (z : S.clock.Panel → Rˣ) (T : ℝ) : Prop where
  pos : 0 < T
  shutter_ok : T * exp (-shutter) ≤ logP p
  mist (i) : Mist (z i) (T * S.clock.speed d.color i)

lemma amplitude_pure (hd : d.Sorted p a s)
    {z : S.clock.Panel → Rˣ} {T : ℝ} (h : Vapor d z T) (b u) :
    near (T * exp (-u)) (amplitude d z b u)
      ((pTag p).z ^ d.swing b p u) := by
  rw [amplitude_eq, Dial.swing]
  apply near_prod_zpow
  intro t
  rw [zpow_mul', zpow_natCast]
  by_cases ht : d.mult t = 0
  · rw [ht, pow_zero, pow_zero]; exact (near _).refl _
  rw [zpow_sub, single]
  exact (near _).pow _ ((near _).div
    (load_pure (hd.le_time t ht) h.pos (by rw [exp_neg]; exact h.mist _) u)
    (load_pure le_rfl h.pos
      (mist_iff.mpr (near_mono (mist_iff.mp mist_beta) h.shutter_ok)) u))

end Coil
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
