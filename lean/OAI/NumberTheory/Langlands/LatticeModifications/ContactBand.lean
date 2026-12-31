module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Budget
public import OAI.NumberTheory.Langlands.LatticeModifications.Speeds
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Palette

/-!
# Speed/temperature margin on the contact bands

With both workers of the same color (and same recut), and contact
measured at that color's speeds, we get **strict room on the
full band between the scalar jumps** for the heat gap reading the
discrepancy. No additional stagger is needed. This includes room
to anchor at a common predecessor at the start of the band.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Real
variable {Leg : Type}

namespace ClockData
variable (c : ClockData Leg)

/-- Speed upper bound for a narrow depth gap. -/
def room (t : c.Color) (i : c.Panel) : ℝ :=
  exp (-c.lower t (c.onset i))

/-- Temperature (coefficient) for the contact heat. -/
def probe (t : c.Color) (i : c.Panel) : ℝ :=
  exp (c.extraTime t i false + c.extraTime t i true - 2 * t (c.onset i))

lemma probe_pos (t : c.Color) (i : c.Panel) : 0 < c.probe t i :=
  exp_pos _

lemma probe_shift (r t i) : c.probe (c.shift r t) i = c.probe t i := by
  simp only [probe, extraTime_shift, shift_apply]
  change exp (_ + _ - 2 * (_ + c.extend r i)) = _
  ring_nf

lemma continuous_probe (i : c.Panel) : Continuous fun t => c.probe t i :=
  (((c.continuous_extraTime ..).add (c.continuous_extraTime ..)).sub
    (continuous_const.mul (continuous_apply _))).rexp

lemma speed_exp (t : c.Color) (i) : c.speed t i = exp (-t (c.onset i)) :=
  (exp_neg _).symm

variable {c} {t : c.Color}

lemma probes {i : c.Panel} (h : 0 < c.slack t (c.onset i)) :
    c.speed t i < c.probe t i * exp (-c.extraTime t i true) ∧
    c.probe t i * exp (-c.extraTime t i false) < c.room t i := by
  obtain ⟨h₁, _, _, h₂⟩ := extraTime_chain h
  simp only [probe, speed_exp, room, ← exp_add, exp_lt_exp]
  constructor
  · linarith only [h₁]
  · linarith only [h₂]

lemma probes_through {i : c.Panel} (h : 0 < c.slack t (c.onset i)) {s : ℝ}
    (hs : s ∈ Set.Icc (c.extraTime t i false) (c.extraTime t i true)) :
    c.probe t i * exp (-s) ∈ Set.Ioo (c.speed t i) (c.room t i) :=
  ⟨(probes h).1.trans_le (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (neg_le_neg hs.2)) (c.probe_pos ..).le),
   lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (neg_le_neg hs.1)) (c.probe_pos ..).le) (probes h).2⟩

lemma speed_lt_room {i : c.Panel} (h : 0 < c.slack t (c.onset i)) :
    c.speed t i < c.room t i := by
  rw [speed_exp, room, exp_lt_exp, neg_lt_neg_iff]
  exact ((c.slack_pos_iff ..).mp h).1

private lemma lower_leg (i : Leg) :
    ∃ j, c.lower t (c.onset (.inl i)) = c.time t (.inl i) j := by
  unfold lower
  split <;> exact ⟨_, rfl⟩

lemma Before.room_lt {i j : Leg} (h : c.Before t i j) :
    c.room t (.inl j) < c.speed t (.inl i) := by
  obtain ⟨k, hk⟩ := lower_leg (t := t) j
  rw [room, speed_exp, exp_lt_exp, neg_lt_neg_iff, hk]
  exact h (c.onsetIdx _) _

lemma Spread.room_lt {b : ℝ} (hb : 0 < b) (h : c.Spread (log b) t) (i j : Leg) :
    c.room t (.inl i) < b * c.speed t (.inl j) := by
  obtain ⟨k, hk⟩ := lower_leg (t := t) i
  rw [room, speed_exp, ← exp_log hb, ← exp_add, exp_lt_exp, hk]
  change -_ < _ + -c.time t (.inl j) (c.onsetIdx _)
  linarith only [h j (c.onsetIdx _) i k]

lemma Strict.speed_native_of_spread {l} {p : ℕ} (h : c.Strict l t) (hp : 0 < p)
    (hs : c.Spread (log p) t) : c.Native p l (c.speed t) where
  pos := c.speed_pos t
  pairwise := h.pairwise.imp (by
    intro i j e
    rw [speed_exp, speed_exp, exp_lt_exp, neg_lt_neg_iff]
    exact e (c.onsetIdx _) (c.onsetIdx _))
  ratio i j := by
    rw [speed_exp, speed_exp, ← exp_log (Nat.cast_pos.mpr hp), ← exp_add, exp_lt_exp]
    change -c.time t (.inl j) (c.onsetIdx _) < _ + -c.time t (.inl i) (c.onsetIdx _)
    linarith only [hs i (c.onsetIdx _) j (c.onsetIdx _)]

end ClockData

namespace Arrangement
variable {n : ℕ} {E : Type}

lemma prev_margin {A : Arrangement n E Leg} {p : ℝ} (hp : 0 < p)
    {t} (h : A.clock.Strict A.order t) (hs : A.clock.Spread (log p) t)
    (i : A.profile.Leg) :
    A.clock.room t (.inl (A.legEquiv i)) <
      A.boxSpeed p (A.clock.speed t) (.inl i.castSucc) := by
  unfold boxSpeed
  generalize e : i.castSucc = k
  cases k using Fin.cases with
  | zero =>
    rcases A.profile.boxWeight_frame p
        (A.clock.speed t ∘ A.panelEquiv) with ⟨hz, _⟩ | ⟨j, _, he⟩
    · exact ((Nat.ne_of_gt (Fin.pos i)) (congrArg Fin.val hz)).elim
    · rw [he]
      exact hs.room_lt hp _ (A.legEquiv j)
  | succ j =>
    have lt : j < i := by
      have : i.val = j.val + 1 := congrArg Fin.val e
      rw [← Fin.val_fin_lt, this]
      exact Nat.lt_succ_self _
    exact ((A.order_pairwise _).mp h.pairwise j i lt).room_lt

end Arrangement
end OAI.NumberTheory.Langlands.LatticeModifications
