module

public import OAI.NumberTheory.Langlands.Score.Score
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Laws, moments and distances (definitions)

See P1 ambient:flags, P7 Wflag:sec:AR2. We use raw rank units throughout.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace OAI.NumberTheory.Langlands

variable {L : Type*} [CompleteLattice L] [Ranked L]

namespace Score

variable (F G : Score L)

def IsLaw (μ : Measure ℝ) : Prop :=
  IsFiniteMeasure μ ∧ ∀ t, μ.real (Ici t) = rk (F.ge t)

def IsPairLaw (μ : Measure (ℝ × ℝ)) : Prop :=
  IsFiniteMeasure μ ∧ ∀ s t, μ.real (Ici s ×ˢ Ici t) = rk (F.ge s ⊓ G.ge t)

open scoped Classical in
/-- Law with upper tail given by level ranks. (The existence fallbacks here
and below are irrelevant in presence of `CutOK`.) -/
def law : Measure ℝ :=
  if h : ∃ μ, F.IsLaw μ then h.choose else 0

open scoped Classical in
/-- Joint law with upper tails given by pairwise intersection ranks. -/
def pairLaw : Measure (ℝ × ℝ) :=
  if h : ∃ μ, F.IsPairLaw G μ then h.choose else 0

theorem isLaw_of_exists (h : ∃ μ, F.IsLaw μ) : F.IsLaw F.law := by
  unfold law
  rw [dite_eq_left h]
  exact h.choose_spec

theorem isPairLaw_of_exists (h : ∃ μ, F.IsPairLaw G μ) : F.IsPairLaw G (F.pairLaw G) := by
  unfold pairLaw
  rw [dite_eq_left h]
  exact h.choose_spec

instance : IsFiniteMeasure F.law := by
  unfold law
  split
  · rename_i h
    exact h.choose_spec.1
  · infer_instance

instance : IsFiniteMeasure (F.pairLaw G) := by
  unfold pairLaw
  split
  · rename_i h
    exact h.choose_spec.1
  · infer_instance

/-- Finite first absolute moment. -/
def L1 : Prop := Integrable (fun x => x) F.law

/-- Finite second moment. -/
def L2 : Prop := Integrable (fun x => x ^ 2) F.law

def mean : ℝ := ∫ x, x ∂F.law

def pair : ℝ := ∫ p, p.1 * p.2 ∂F.pairLaw G

def d1 : ℝ := ∫ p, |p.1 - p.2| ∂F.pairLaw G

def d2 : ℝ := Real.sqrt (∫ p, (p.1 - p.2) ^ 2 ∂F.pairLaw G)

end Score

/-- Score with finite second moment. -/
@[ext] structure Score2 (L : Type*) [CompleteLattice L] [Ranked L] extends Score L where
  l2 : toScore.L2

instance : Coe (Score2 L) (Score L) := ⟨Score2.toScore⟩

theorem Score2.toScore_injective : Function.Injective (Score2.toScore (L := L)) :=
  fun _ _ h => Score2.ext (congrArg Score.ge h)

instance : PartialOrder (Score2 L) := PartialOrder.lift _ Score2.toScore_injective

end OAI.NumberTheory.Langlands
