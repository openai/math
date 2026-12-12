module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Activation
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Transfer
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.StepComparison

/-! # Reading the glows data
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

variable [Digit]

open StateSpace LimitStates

-- Absorb the scale in the bond.
lemma StateSpace.Close.atUnit {A : Arena} {t : Therm} {ι : Type} [Finite ι] {x : StateSpace A t ι}
    {a : Bond} {S : ℝ} (h : x.Close a S) :
    x.Localized := by
  let b : Bond := { a with delay := ⌈a.delay * max 1 S⌉₊ }
  refine ⟨b, fun n hn => h n ?_⟩
  exact (Nat.le_ceil _).trans (by simpa only [Bond.Ready, max_self, mul_one] using hn)

variable {α : Type} {B : Batch α} {t : Therm}

lemma Activation.MaxwellEstimates.localized {ι : Type} [Finite ι] {x : BandFamily B t ι} {K b}
    (h : Activation.MaxwellEstimates K b x) (i : α) :
    (x i).Localized :=
  (h.close i).atUnit

variable [FullBand.Core] [B.VanishingBatch]

namespace Activation.Diamond

variable {a : Activation B} {K : OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.LogScale B.U} {b : Bond} (h : a.Diamond K t b)
include h

lemma shows_r : (a.red t).Shows (a.R t) :=
  (FullBand.maxwell_live (.of_forall h.red_glows.localized) (.of_forall h.red)).shows

lemma shows_p : (a.plus t).Shows (a.P t) :=
  (FullBand.cmaxwell_live (.of_forall h.plus_glows.localized) (.of_forall h.plus)).shows

lemma shows_n : (a.minus t).Shows (a.N t) :=
  (FullBand.cmaxwell_live (.of_forall h.minus_glows.localized) (.of_forall h.minus)).shows

lemma shows_rc [TensorFacts] : (a.red t).toComplex.Shows (a.RC t) :=
  h.shows_r.toComplex

end Activation.Diamond

variable [MaxwellConstruction]

lemma LimitStates.Batch.shows_m (B : Batch α) [B.VanishingBatch] (t : Therm) :
    (B.marker t).Shows (B.M t) :=
  (FullBand.maxwell_live (.of_forall fun _ => localized_marker)
    (.of_forall fun _ => rmaxwell_marker)).shows

lemma LimitStates.Batch.shows_mc [TensorFacts] (B : Batch α) [B.VanishingBatch] (t : Therm) :
    (B.marker t).toComplex.Shows (B.MC t) :=
  (B.shows_m t).toComplex

lemma LimitStates.Batch.step_m (B : Batch α) [B.VanishingBatch] (t : Therm) :
    (B.M t).StepAt 0 := by
  obtain ⟨a,_,h⟩ := marker_bounds t.width
  exact ⟨_, a, B.shows_m t, .of_forall fun _ =>
    ⟨(h le_rfl).2.1, (h le_rfl).2.2.1⟩⟩

lemma LimitStates.Batch.step_mc [TensorFacts] (B : Batch α) [B.VanishingBatch] (t : Therm) :
    (B.MC t).StepAt 0 := by
  obtain ⟨a,_,h⟩ := marker_bounds t.width
  exact ⟨_, a.fan Bool, B.shows_mc t, .of_forall fun _ =>
    ⟨(tails_pile fun _ => (h le_rfl).2.1).reindex _,
     (tails_pile fun _ => (h le_rfl).2.2.1).reindex _⟩⟩

end OAI.NumberTheory.Transcendence.PeriodBounds
