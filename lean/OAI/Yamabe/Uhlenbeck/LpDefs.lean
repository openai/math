module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import OAI.Yamabe.Rn.Coordinates

namespace OAI

/-!
# Lp bounds without measurability assumptions

`LpBound μ p f C` bounds a possibly non-measurable field by a measurable
majorant of Lp norm ≤ C. Useful for vector bundle sections described via
arbitrary pointwise trivializations: asserting `MemLp` of the raw field
would not work. Avoids repetition of measurability side goals during
estimation; only when integrating do we need measurability.

The wrapper `UniformLpBound l μ p f` for a family asks for a single real constant C
which works eventually.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace Yamabe.Uhlenbeck.Estimates

variable {X E F : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
  [NormedAddCommGroup F]

/-- Bounded in Lp by C (via an a.e. measurable majorant). -/
def LpBound (μ : Measure X) (p : ℝ≥0∞) (f : X → E) (C : ℝ) : Prop :=
  ∃ g : X → ℝ, (∀ᵐ x ∂μ, ‖f x‖ ≤ g x) ∧ MemLp g p μ ∧ lpNorm g p μ ≤ C

/-- Eventual uniform Lp bound. -/
def UniformLpBound {ι : Type*} (l : Filter ι) (μ : Measure X) (p : ℝ≥0∞)
    (f : ι → X → E) : Prop :=
  ∃ C, ∀ᶠ i in l, LpBound μ p (f i) C

/-- Ball about zero, punctured iff requested. -/
def region (punc : Bool) (r : ℝ) : Set E4 :=
  {x | ‖x‖ < r ∧ (punc = true → x ≠ 0)}

lemma isOpen_region (punc : Bool) (r : ℝ) : IsOpen (region punc r) := by
  apply (isOpen_lt continuous_norm continuous_const).inter
  change IsOpen {x : E4 | punc = true → x ≠ 0}
  cases punc
  · simp
  · simpa using! isOpen_ne_fun continuous_id' (continuous_const (y := (0:E4)))

lemma region_mono {punc : Bool} {r s : ℝ} (h : s ≤ r) : region punc s ⊆ region punc r :=
  fun _ hx => ⟨hx.1.trans_le h, hx.2⟩

instance (punc : Bool) (r : ℝ) : IsFiniteMeasure (volume.restrict (region punc r)) := by
  constructor
  rw [Measure.restrict_apply_univ]
  refine lt_of_le_of_lt (measure_mono (t := Metric.ball 0 r) ?_) measure_ball_lt_top
  intro x h
  simpa [Metric.mem_ball] using h.1

/-- Interior-uniform Lp bounds on a ball (or punctured ball). -/
def InteriorLpBound {ι : Type*} (l : Filter ι) (punc : Bool) (r : ℝ) (p : ℝ≥0∞)
    (f : ι → E4 → E) : Prop :=
  ∀ s : ℝ, 0 < s → s < r → UniformLpBound l (volume.restrict (region punc s)) p f

end Yamabe.Uhlenbeck.Estimates

end

end OAI
