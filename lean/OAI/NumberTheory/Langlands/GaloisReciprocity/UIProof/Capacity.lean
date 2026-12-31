module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SourceAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeTrivial
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FBand.Partition
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.RankLaws
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Kernel capacities for scalar tape boxes

On primal tapes we want translation scaling of both interval
profiles in the source, on
* [bottom, kernel] (`lo`, capacity),
* [kernel, top] (`hi`, optimum above kernel).

We also want capacity independence of tape up to multiplier.
These follow directly from kernel translation invariance,
optimization, and transpose, applied to the trivial label phase
on common PNT sample. No broadness needed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.UIProof

open ArithmeticIntersections Arith
open scoped Ac

open TimeGroup

variable {S : Arith} {Q : PrimePlaces S} {L : ℝ}

structure Prepared (A : Tape Q L) : Prop where
  valid : A.Valid
  uses : A.uses = Set.univ

abbrev lo [Coherent S] (A : Tape Q L) (w : ℝ) (X : Box L) :=
  (A.T w).degree.capacity (A.evG X w).ker

abbrev hi [Coherent S] (A : Tape Q L) (w : ℝ) (X : Box L) :=
  (A.T w).degree.optVal (A.evG X w).ker ⊤

namespace Prepared

private abbrev src (A : Tape Q L) := (A.trivialLabel Unit).source
private abbrev samp (Q : PrimePlaces S) := (PrimeMotion.trivial Q Unit Set.univ).sample

private lemma right (X : Box L) (d : ℝ) : (X.profile (G := Unit)).right
    (Multiplicative.ofAdd d, 1) = (X.shift d).profile := by
  classical
  ext z
  rw [Profile.right_apply, Box.profile_apply, Box.profile_apply]
  simp [Box.shift, FBand.mem_shift_region, sub_eq_add_neg]

variable {A B : Tape Q L} {w : ℝ} [Ambient S]

private lemma kernel (h : Prepared A) (X : Box L) (hw : 0 ≤ w) :
    (src A).ker w X.profile = (A.evG X w).ker :=
  (Tape.Valid.trivial_label _ _).kernel_profile h.valid hw X

variable [PNT.PrimeTheorem] [HaveTapeSource]

private lemma good (h : Prepared A) : (src A).Good (samp Q) 1 := by
  have hp := h.valid.trivial_phase Unit
  rw [h.uses] at hp
  exact hp.source_good

private lemma surface (h : Prepared A) (X : Box L) (hw : 0 ≤ w) (t : ℝ) :
    (src A).surface X.inside w t = lo A w X t / A.mult := by
  rw [KernelSource.surface, ite_eq_left hw, h.good.toRankLaws.ker_congr_ae hw X.ae_inside,
    h.kernel X hw]

variable [KernelAPI]

lemma compare (h : Prepared A) (h' : Prepared B) (ha : A.mult = 1)
    (X : Box L) (hw : 0 ≤ w) (t : ℝ) :
    lo B w X t = B.mult * lo A w X t := by
  rw [mul_comm, ← div_eq_iff h'.valid.mult_pos.ne']
  have eq := ((h'.good.pair h.good).transpose X.inside_lsc w t).trans
    ((h.good.pair h.good).transpose X.inside_lsc w t).symm
  rw [h'.surface X hw, h.surface X hw, ha, div_one] at eq
  exact eq

lemma move [OptimizationAPI] (h : Prepared A) (X : Box L) (hw : 0 ≤ w) (d t : ℝ) :
    lo A w (X.shift d) (Real.exp d * t) = Real.exp d * lo A w X t ∧
    hi A w (X.shift d) (Real.exp d * t) = (Real.exp d : EReal) * hi A w X t := by
  let z : TimeGroup Unit := (Multiplicative.ofAdd d, 1)
  have sections := h.good.sectionLaws
  have action := h.good.sample.action
  have neutral := h.valid.neutral hw
  have core : (samp Q).Core (A.T w) (A.evG X w).ker := by
    rw [← h.kernel X hw]
    exact sections.core_ker hw _
  have act : (samp Q).act (A.T w) z (A.evG X w).ker = (A.evG (X.shift d) w).ker := by
    have eq := sections.act_ker hw X.profile (Multiplicative.ofAdd d, 1)
    rw [right, h.kernel _ hw, h.kernel _ hw] at eq
    exact eq
  constructor
  · unfold lo
    rw [← act]
    exact sections.capacity_act core z t
  · have problem : (samp Q).Problem (A.T w) (A.evG X w).ker ⊤ [] :=
      ⟨core, action.core_top neutral, le_top,
       Bundle.d_ne_bot.mpr (Bundle.rational_ker _ _ _), by simp [CutTilt.Uses]⟩
    have eq := h.good.optimizerLaws.optVal_act problem z t
    have nil : (samp Q).actTilt (A.T w) z [] = [] := rfl
    rw [act, action.act_top neutral, nil, CutTilt.charges_nil, add_zero] at eq
    exact eq

end Prepared

end OAI.NumberTheory.Langlands.GaloisReciprocity.UIProof
