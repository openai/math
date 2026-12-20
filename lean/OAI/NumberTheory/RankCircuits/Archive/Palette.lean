module
public import OAI.NumberTheory.RankCircuits.Archive.Frequency

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous
open Igneous NSA Growth ScaleSeq Square


def lowWidth := hexp (hlog wickRatio / 10)

@[trop_trigger lowWidth] theorem lowWidth_rule :
    0 < lowWidth ∧ lowWidth ^ 10 = wickRatio := by
  have h : 0 < wickRatio := by trop
  unfold lowWidth
  standardize with h
  refine ⟨Real.exp_pos _,?_⟩
  rw [← Real.exp_nat_mul, show (↑(10 : ℕ) : ℝ) * (Real.log _ / ↑(10 : ℕ)) = _ from ?_,
    Real.exp_log h]
  ring

@[internal,trop_unfold]
def LowFreq (a : ℝˢ) := (Q 20000000)⁻¹ ≤ a ∧ a ≤ wickRatio ^ 8

/-- VF palette of low slots. -/
@[internal,trop_unfold]
def Low (s : Slot) :=
  LowFreq s.a ∧
  lowWidth / 2 ≤ s.ell ∧ s.ell ≤ 2 * lowWidth ∧
  wickRatio ^ 2 / 2 ≤ s.t ∧ s.t ≤ 2 * wickRatio ^ 2

theorem Low.good {s : Slot} (h : Low s) : s.Good (QS 20000000) := by trop

@[internal] def lowSlot (a : ℝˢ) := stampSlot a lowWidth (wickRatio ^ 2)

theorem lowSlot_eq {a : ℝˢ} (ha : 0 < a) :
    (lowSlot a).a = a ∧ (lowSlot a).ell = lowWidth ∧ (lowSlot a).t = wickRatio ^ 2 :=
  stampSlot_eq (by trop)

theorem lowSlot_low {a : ℝˢ} (ha : LowFreq a) : Low (lowSlot a) := by
  rw [Low]; rcases lowSlot_eq (a:=a) (by trop) with ⟨e,f,g⟩
  rw [e,f,g]
  trop

def low0 := lowSlot (wickRatio ^ 8)

@[trop_trigger HB.a, trop_trigger HB.ell, trop_trigger Slot.t]
theorem low0_eq :
    low0.I.a = wickRatio ^ 8 ∧ low0.I.ell = lowWidth ∧ low0.t = wickRatio ^ 2 :=
  lowSlot_eq (by trop)

theorem low0_low : Low low0 := lowSlot_low (by trop)

end OAI.NumberTheory.RankCircuits.Igneous
