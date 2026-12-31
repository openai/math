module

public import OAI.NumberTheory.Langlands.LabelScale
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Sensor scale for the thermal seam

We take an outer limit along `u`, with repetition count `reps n`. Inner limits
(thermal depth etc.) are detailed in `Thread.Index`.

This and the other `Thread` files form part of an alternative route using Paper I
realization Q to construct Paper VII Wave by connectors, avoiding most clouds.
Compare Paper I realization F, where the repetition count has
a factor of two in its relation to the squared seam scale.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Filter

abbrev u : UFrame ℕ := UFrame.omega

/-- Scale of seam length. -/
def zoom (n : ℕ) : ℝ := 2 ^ n

/-- Standard repetition count. -/
def reps (n : ℕ) : ℕ := 4 ^ n

lemma zoom_pos (n : ℕ) : 0 < zoom n := pow_pos (by norm_num) _

lemma reps_pos (n : ℕ) : 0 < reps n := Nat.pow_pos (by decide)

lemma cast_reps (n : ℕ) : (reps n : ℝ) = zoom n ^ 2 := by
  simp only [reps, Nat.cast_pow, Nat.cast_ofNat, zoom]
  rw [pow_right_comm (2 : ℝ)]
  norm_num

lemma tendsto_zoom : Tendsto zoom u.f atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).mono_left
    UFrame.omega_le_atTop

lemma tendsto_reps : Tendsto reps u.f atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 4)).mono_left
    UFrame.omega_le_atTop

abbrev scale : LabScale ℕ := ⟨u, fun n => reps n, by simpa using reps_pos⟩

abbrev kit := scale.kit

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
