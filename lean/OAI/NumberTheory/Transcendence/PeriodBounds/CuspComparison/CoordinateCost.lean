module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Coordinates
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Raise
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Crop

/-! # Quantitative form of the phase lower bound
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

variable [Digit]

local notation "b₀" => Digit.val

lemma kernel_fixed [Arena.Facts] {A : Arena} {P K : Type} (s : ℝ≥0) (a : A (P × K)) :
    gradeK (.refl _) (raise s a) = gradeK (.refl _) a := by
  let e := Equiv.refl (P × K)
  have split (x : A (P × K)) : grade x = gradeQ e x ⊠ gradeK e x :=
    (congrArg grade (run_id x)).symm.trans (grade_pack e x)
  have f := grade_raise a s
  rw [split, split, raise_pack] at f
  have g := congrArg (gradeK e ∘ run e.symm) f
  simp only [Function.comp_apply, gradeK_pack] at g
  exact g

variable {A : Arena} {ι κ : Type} {B : DigitBand ι} {lead : κ ↪ ι}
variable [Finite ι]

lemma slot_step (A : Arena) (B : DigitBand ι) (lead : κ ↪ ι) (d : ℕ) (t : Therm) :
    (slot B lead d).step A t 0 = A.anchor _ t.l := by
  have sub : Subsingleton (Labels ((slot B lead d).high (fun _ => 0))) := by
    have (i : ι) : Subsingleton (Word ((slot B lead d).high (fun _ => 0) i)) := by
      apply Word.tiny
      by_cases hi : i ∈ Set.range lead
      · rcases hi with ⟨j,rfl⟩
        simp [DigitBand.high, slot_on, Region.dark, Region.len]
      · simp [DigitBand.high, slot_rest _ _ _ hi, Region.len]
    unfold Labels
    infer_instance
  rw [DigitBand.step, DigitBand.steps, DigitBand.Parts.splice,
    (Subsingleton.elim (A.anchor _ t.u) (A.anchor _ t.l)),
    ← anchor_prod, run_anchor]

def Meter.bill {A : Arena} [Fintype κ] (m : Meter A) (k : ℝ) (d : ℕ) (D : ℝ)
    (u : ℝ) {X : Type} (a : A X) (z : κ → X → ℂ) : ℝ :=
  ∑ j, √(Real.log ((b₀:ℝ)^d)) * (2 * (m.fee u a (tone (z j) (whistle k (b₀^d))) +
    4 * ((D + 1) * (16 * ((b₀:ℝ)^d / k)))))

variable [Arena.Facts] {d : ℕ}

lemma len_slot_le (h : slot B lead d ≤ B) {t : Therm}
    {a : A (Labels B)} (ha : Caps t.l t.u a) :
    A.length (slotState lead d a) ≤ t.u * width (Labels (slot B lead d)) := by
  rw [slotState, dite_eq_left h]
  exact Upper.length_le ((ha.gradeK (B.cut _).good).gradeQ (DigitBand.finish h).good).upper

lemma sandwich (h : slot B lead d ≤ B) {l : ℝ}
    {a : A (Labels B)} (ha : Lower l a) (s : ℝ≥0) :
    -A.length (slotState lead d a) ≤ slotEntropy lead d a s ∧
      slotEntropy lead d a s ≤ -(l * width (Labels (slot B lead d))) := by
  rw [slotState, dite_eq_left h, slotEntropy, dite_eq_left h, DigitBand.crop]
  let e := (B.cut (slot B lead d).lo).split
  let b := (DigitBand.finish h).split
  constructor
  · rw [gradeQ_length, neg_neg]
    have hp : gradeK (.refl _) (run e a) = gradeK e a := by
      unfold gradeK
      rw [show run (Equiv.refl _) (run e a) = run e a from run_id _]
    rw [← hp, ← kernel_fixed s]
    apply entropy_gradeK
  · have hot : Lower l (raise s (run e a)) := lower_flow (ha.run e) _ _
    apply (entropy_via_digit b _ l).trans
    rw [defect_eq_zero _ _ _ (hot _), add_zero]

lemma step_base (B : DigitBand ι) (t : Therm) : Lower t.l (B.step A t 0) :=
  Lower.run (Lower.pack (lower_anchor A t.l) (Lower.mono (lower_anchor A t.u) t.le)) _

lemma cold_entropy [DigitBand.CropLaw] [FlagInterpolation A] [Fold A] (h : slot B lead d ≤ B)
    (t : Therm) (s : ℝ≥0) :
    slotEntropy lead d (B.step A t 0) s = -(t.l * width (Labels (slot B lead d))) := by
  obtain ⟨lo,hi⟩ := sandwich h (step_base (A := A) B t) s
  rw [slotState, dite_eq_left h, DigitBand.crop_step, slot_step, length_anchor] at lo
  exact hi.antisymm lo

namespace Meter.Laws

variable [Fold A] {m : Meter A} {k : ℝ} {toll : ℝ → ℝ}
  (laws : Laws m k toll) (hk : 0 < k)
variable [Fintype κ] (t : Therm)
  {D : ℝ} (hd : 0 ≤ D) {z : κ → Labels B → ℂ} (g : Direct lead d D z)
  {a : A (Labels B)} (ha : Lower t.l a)
include laws hk hd g ha

lemma hot_entropy (s : ℝ≥0) (hs : t.width ≤ s) :
    slotEntropy lead d a s ≤ -(t.u * width (Labels (slot B lead d))) +
      m.bill k d D t.u a z := by
  rw [slotEntropy, dite_eq_left g.room]
  have e := laws.digit_heated (B.cut _).split (DigitBand.finish g.room).split
    (insertSlot B lead d) hk t.le ha s hs z hd g.bound g.predict
  simp only [Nat.cast_pow] at e
  exact e

lemma hot_length :
    t.u * width (Labels (slot B lead d)) ≤
      A.length (slotState lead d a) + m.bill k d D t.u a z := by
  let s : ℝ≥0 := ⟨t.width,t.width_nonneg⟩
  have e := (sandwich g.room ha s).1.trans (laws.hot_entropy hk t hd g ha s le_rfl)
  linear_combination e

theorem score [DigitBand.CropLaw] [FlagInterpolation A] :
    Nat.card κ * t.width ^ 2 * Real.log ((b₀:ℝ)^d) -
      2 * t.width * m.bill k d D t.u a z ≤ dist a (B.step A t 0) ^ 2 := by
  have lens := laws.hot_length hk t hd g ha
  have cost : 0 ≤ dist (slotState lead d a) (A.anchor _ t.l) ^ 2 +
      2 * t.width * (t.l * width (Labels (slot B lead d)) - A.length (slotState lead d a)) +
      t.width ^ 2 * width (Labels (slot B lead d)) := by
    rw [dist_comm, ← A.length_anchor, ← A.dist_shift_sq]
    positivity
  have d₀ : dist (slotState lead d a) (A.anchor _ t.l) ≤ dist a (B.step A t 0) := by
    rw [← slot_step, ← DigitBand.crop_step g.room t, slotState, dite_eq_left g.room]
    exact (dist_gradeQ ..).trans (dist_gradeK ..)
  refine le_trans ?_ (pow_le_pow_left₀ dist_nonneg d₀ _)
  rw [width_slot] at cost lens
  have gain := mul_le_mul_of_nonneg_left lens t.width_nonneg
  unfold Therm.width at cost gain ⊢
  linear_combination cost + 2 * gain

end Meter.Laws
end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
