module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Definition
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Transfer

/-!
# Comparison to steps

*Arithmetic estimates* E8. Objects like a step with variable
threshold, via existence of representatives with two-sided tail bounds.
Also comparison for one-sided tail bounds.

Thresholds in absolute digit coordinates, may vary along the ultrafilter.
Uniformity of the tail bounds: a single `Bond` works ultrafilter-eventually.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Filter Topology LimitStates
open scoped Alphabet

namespace StateSpace

variable [Digit] {A : Arena} {t : Therm} {I : Type} [Finite I] in
structure Both (x : StateSpace A t I) (a : Bond) (j : ℤ) : Prop where
  low : x.Tails a .low j
  high : x.Tails a .high j

/-- Additional pointwise tail estimates. -/
class DigitTailLaws : Prop where
  ticks_tails [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {I : Type} [Finite I]
      {x : StateSpace A t I} {a s j} (h : x.Tails a s j) (z : ℤ) :
    (x.dial (z * Real.log Digit.val)).Tails a s (j + z)

  both_dial [Digit] {I : Type} [Finite I] (w : ℝ) (a : Bond) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ {x : StateSpace A t I} {j}, x.Both a j → ∀ z,
        (x.dial z).Both b (j + Digit.index z)

  both_slice [Digit] {I : Type} [Finite I] (w : ℝ) (a : Bond) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ {x : StateSpace A t I} {j}, x.Both a j → ∀ s,
        (x.sliceLow s).Both b j ∧ (x.sliceHigh s).Both b j

  both_grade [Digit] {I : Type} [Finite I] (w : ℝ) (a : Bond) :
    ∃ K : ℝ, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ {x : StateSpace A t I} {j}, x.Both a j → ∀ J : DigitBand I,
        let e := (J.cut fun _ => j).split
        let lo := Labels (J.low fun _ => j)
        let hi := Labels (J.high fun _ => j)
        |A.length (Arena.gradeQ e (x.restrict J)) - A.length (A.anchor lo t.l)| ≤ K ∧
        |A.length (Arena.gradeK e (x.restrict J)) - A.length (A.anchor hi t.u)| ≤ K

export DigitTailLaws (ticks_tails both_dial both_slice both_grade)

end StateSpace

section

variable [Digit] [Arena.Facts] {α : Type} {B : Batch α} {t : Therm} {I : Type} [Finite I]

namespace FullBand

def StepAt (x : FullBand B t I) (j : α → ℤ) : Prop :=
  ∃ (r : BandFamily B t I) (a : Bond), r.Shows x ∧ ∀ᶠ i in B.U, (r i).Both a (j i)

def HasTail (x : FullBand B t I) (s : Tail) (j : α → ℤ) : Prop :=
  ∃ (r : BandFamily B t I) (a : Bond), r.Shows x ∧ ∀ᶠ i in B.U, (r i).Tails a s (j i)

section
variable {x : FullBand B t I} {j : α → ℤ}

lemma StepAt.low (h : x.StepAt j) : x.HasTail .low j := by
  obtain ⟨r,a,s,e⟩ := h
  exact ⟨r,a,s,e.mono fun _ b => b.low⟩

lemma StepAt.high (h : x.StepAt j) : x.HasTail .high j := by
  obtain ⟨r,a,s,e⟩ := h
  exact ⟨r,a,s,e.mono fun _ b => b.high⟩

end

class StepRules (B : Batch α) (t : Therm) (I : Type) [Finite I] : Prop where
  exists_stepAt (j) : ∃ x : FullBand B t I, x.StepAt j ∧ x.RMaxwell

  le_high {x : FullBand B t I} {j} (h : x.StepAt j) :
    ∀ {y : FullBand B t I} {k}, y.HasTail .high k → (∀ᶠ i in B.U, k i ≤ j i) → x ≤ y

  ge_low {x : FullBand B t I} {j} (h : x.StepAt j) :
    ∀ {y : FullBand B t I} {k}, y.HasTail .low k → (∀ᶠ i in B.U, j i ≤ k i) → y ≤ x

  pure {x : FullBand B t I} {j} (h : x.StepAt j) : x.Pure

  length {x : FullBand B t I} {j} (h : x.StepAt j) :
    x.length = B.eval fun i => -(Nat.card I * t.width * j i * Real.log Digit.val)

  restrict_length {x : FullBand B t I} {j} (h : x.StepAt j) (J) :
    (x.restrict J).length =
      B.eval fun i => (B.arena i).length ((J i).step (B.arena i) t (j i))

  restrict_pureOn {x : FullBand B t I} {j} (h : x.StepAt j) (J) :
    (x.restrict J).PureOn t.l t.u

  restrict_anchors {x : FullBand B t I} {j} (h : x.StepAt j) (J : α → DigitBand I) :
    let e := fun i => ((J i).cut fun _ => j i).split
    (x.restrict J).gradeQ e = Obj.anchor _ _ t.l ∧
    (x.restrict J).gradeK e = Obj.anchor _ _ t.u

  fullIn_anchors {x : FullBand B t I} {j} (h : x.StepAt j) (u) :
    let e := fun p : α × ℕ => ((radial p.2 : DigitBand I).cut fun _ => j p.1).split
    (x.fullIn u).gradeQ e = Obj.anchor _ _ t.l ∧
    (x.fullIn u).gradeK e = Obj.anchor _ _ t.u

  profile {x : FullBand B t I} {j} (h : x.StepAt j) {θ} (hj : B.AtDigit j θ) : x.Profile θ

  sliceLow {x : FullBand B t I} {j} (h : x.StepAt j) (s) : (x.sliceLow s).StepAt j
  sliceHigh {x : FullBand B t I} {j} (h : x.StepAt j) (s) : (x.sliceHigh s).StepAt j
  dial {x : FullBand B t I} {j} (h : x.StepAt j) (s) :
    (x.dial s).StepAt (fun i => j i + Digit.index (s i))

export StepRules (exists_stepAt)

namespace StepAt
export StepRules
  (le_high ge_low pure length restrict_length restrict_pureOn
    restrict_anchors fullIn_anchors profile sliceLow sliceHigh dial)
end StepAt

end FullBand
end

namespace FullBand

class BandStepComparison : Prop extends Core, StateSpace.DigitTailLaws where
  rules [Digit] {α : Type} (B : Batch α) [B.VanishingBatch] (t : Therm)
    (I : Type) [Finite I] : StepRules B t I

attribute [instance] BandStepComparison.rules

namespace StepAt

variable [Digit] [BandStepComparison] {α : Type} {B : Batch α} [B.VanishingBatch] {t : Therm}
variable {I : Type} [Finite I]
variable {x y : FullBand B t I} {j k : α → ℤ}

lemma le (h : x.StepAt j) (g : y.StepAt k) (e : ∀ᶠ i in B.U, k i ≤ j i) : x ≤ y :=
  h.le_high g.high e

lemma uniq (h : x.StepAt j) (g : y.StepAt j) : x = y :=
  le_antisymm (h.le g (Eventually.of_forall fun _ => le_rfl))
    (g.le h (Eventually.of_forall fun _ => le_rfl))

lemma rMaxwell (h : x.StepAt j) : x.RMaxwell := by
  obtain ⟨z,g,p⟩ := exists_stepAt (B := B) (t := t) (I := I) j
  rwa [h.uniq g]

lemma le_total (h : x.StepAt j) (g : y.StepAt k) : x ≤ y ∨ y ≤ x := by
  rcases B.U.eventually_or.mp (Eventually.of_forall fun i => _root_.le_total (k i) (j i)) with e | e
  · exact Or.inl (h.le g e)
  · exact Or.inr (g.le h e)

lemma le_iff (h : x.StepAt j) (g : y.StepAt k) : x ≤ y ↔ x.length ≤ y.length :=
  ⟨length_mono, fun e =>
    (h.le_total g).elim id fun p => (eq_of_length_le p e).ge⟩

lemma eq_iff (h : x.StepAt j) (g : y.StepAt k) : x = y ↔ x.length = y.length := by
  rw [le_antisymm_iff, h.le_iff g, g.le_iff h, ← le_antisymm_iff]

lemma length_eq (h : x.StepAt j) :
    x.length = -(algebraMap ℝ _ (Nat.card I * t.width) *
      B.eval (fun i => j i * Real.log Digit.val)) := by
  rw [h.length, ← B.eval_const_mul, ← B.eval_neg]
  simp [mul_assoc]

lemma length_of (h : x.StepAt j) {θ} (hj : B.AtDigit j θ) :
    x.length = algebraMap ℝ _ (-(Nat.card I * t.width * θ)) := by
  rw [h.length_eq, B.eval_tendsto_iff.mpr hj, map_neg, ← map_mul]

lemma congr (h : x.StepAt j)
    (e : B.eval (fun i => j i * Real.log Digit.val) = B.eval (fun i => k i * Real.log Digit.val)) :
    x.StepAt k := by
  obtain ⟨z,g,_⟩ := exists_stepAt (B := B) (t := t) (I := I) k
  have : x = z := by rw [h.eq_iff g, h.length_eq, g.length_eq, e]
  exact this.symm ▸ g

lemma congr_of (h : x.StepAt j) {θ} (hj : B.AtDigit j θ) (hk : B.AtDigit k θ) : x.StepAt k :=
  h.congr ((B.eval_tendsto_iff.mpr hj).trans (B.eval_tendsto_iff.mpr hk).symm)

end StepAt

end FullBand

end OAI.NumberTheory.Transcendence.PeriodBounds
