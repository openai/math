module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Bass
public import OAI.NumberTheory.Langlands.ScoreSpace
public import Mathlib.Topology.MetricSpace.Isometry
public import OAI.NumberTheory.Langlands.Score.ScoreBounds
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.ScoreClip
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.Score.PairLayer
import OAI.NumberTheory.Langlands.PairInd
import OAI.NumberTheory.Langlands.CAT0IsometricInheritance
import OAI.NumberTheory.Langlands.ConeSumMap

/-!
# Cube of flags

Embedding criterion: on a finite-rank lattice, any family of indicator
points with the right pairings, taking pairs of chains into flats, extends
isometrically from indicator flags to all flags in the unit cube.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Twin

def cube (L : Type*) [CompleteLattice L] [Ranked L] : Set (Score2 L) :=
  {F | F.InRange 0 1}

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

def tag (x : L) : cube L :=
  ⟨Score2.ind x, Score.inRange_ind x⟩

lemma closed_cube : IsClosed (cube L) := by
  have he : cube L = {F | F.clip 0 1 = F} := by
    ext F
    change F.InRange 0 1 ↔ _
    constructor
    · exact fun h ↦ Score2.ext (congrArg Score.ge h.clip_eq)
    · intro h
      rw [← h]
      exact Score.inRange_clip _ zero_le_one
  rw [he]
  exact isClosed_eq (Score2.continuous_clip ..) continuous_id

instance : CompleteSpace (cube L) := by
  let := closed_cube (L := L)
  infer_instance

lemma convex_cube : GeoConvex (cube L) := by
  intro F hF G hG t ht hu
  rw [Score2.interp_eq _ _ ht hu]
  have s := (Score.InRange.scale hF (sub_nonneg.mpr hu)).add (Score.InRange.scale hG ht)
  change (F.toScore.scale (1-t) + G.toScore.scale t).InRange _ _
  simpa using s

instance : CAT0 (cube L) := convex_cube.cat

def stepTime (F : cube L) (x : L) : Set ℝ := {t | t ∈ Set.Ioc 0 1 ∧ F.1.ge t = x}

omit [CutOK L] in
lemma measurable_stepTime (F : cube L) (x : L) : MeasurableSet (stepTime F x) := by
  apply Set.OrdConnected.measurableSet
  constructor
  rintro a ⟨⟨al,-⟩,ae⟩ b ⟨⟨-,bh⟩,be⟩ t ⟨tl,th⟩
  exact ⟨⟨al.trans_le tl, th.trans bh⟩, le_antisymm
    ((F.1.ge_antitone tl).trans_eq ae) (be.symm.trans_le (F.1.ge_antitone th))⟩

def stepWt (F : cube L) (x : L) : ℝ := volume.real (stepTime F x)

def steps (F : cube L) : Finset L := by
  classical
  exact if h : (Set.range F.1.ge).Finite then h.toFinset else ∅

omit [CutOK L] in
lemma mem_steps {F : cube L} (h : F.1.FiniteStep) (x) :
    x ∈ steps F ↔ x ∈ Set.range F.1.ge := by
  rw [steps, dite_eq_left (show (Set.range F.1.ge).Finite from h)]
  exact Set.Finite.mem_toFinset _

lemma pair_cube_steps {F : cube L} (h : F.1.FiniteStep) (G : Score2 L) :
    pairing G F.1 = ∑ x ∈ steps F, stepWt F x * pairing G (.ind x) := by
  classical
  let f (x : L) := (stepTime F x).indicator fun _ ↦ pairing G (.ind x)
  have ht (x : L) : volume (stepTime F x) < ⊤ :=
    (measure_mono (show stepTime F x ⊆ Set.Ioc 0 1 from fun _ hx ↦ hx.1)).trans_lt
      measure_Ioc_lt_top
  have hf (x : L) : Integrable (f x) :=
    (integrable_indicator_iff (measurable_stepTime ..)).mpr (integrableOn_const (ht x).ne)
  have eq (t : ℝ) : G.pairLayer F.1 t = ∑ x ∈ steps F, f x t := by
    rw [Finset.sum_eq_single_of_mem _ ((mem_steps h _).mpr ⟨t,rfl⟩)
      (fun y _ ne ↦ Set.indicator_of_notMem (s := stepTime F y) (fun h ↦ ne h.2.symm) _)]
    simp only [stepTime, Set.indicator, Set.mem_ofPred, and_true, Set.mem_Ioc, Score.pairLayer,
      Score2.pairing_eq, Score2.toScore_ind]
    rcases le_or_gt t 0 with hs|hs
    · rw [Score.InRange.ge_eq_top F.2 hs]
      simp [hs, not_lt.mpr hs]
    rcases le_or_gt t 1 with hu|hu
    · simp [not_le.mpr hs, hs, hu]
    rw [Score.InRange.ge_eq_bot F.2 hu]
    simp [not_le.mpr hs, not_le.mpr hu]
  rw [Score2.pairing_eq, (G.l2.pair_by_layer F.1.l2).2, funext eq,
    integral_finsetSum _ (fun x _ ↦ hf x)]
  apply Finset.sum_congr rfl
  intro x _
  rw [show f x = _ from rfl, integral_indicator (measurable_stepTime ..), setIntegral_const]
  rfl

variable {X : Type*} [MetricSpace X] [Zero X]

structure MapsCube (p : L → X) : Prop where
  finite (F : cube L) : F.1.FiniteStep
  pair (x y : L) : pairing (p x) (p y) = rk (x ⊓ y)
  joint (F G : cube L) : ∃ s : Set X, Plain s ∧
    (∀ t, p (F.1.ge t) ∈ s) ∧ (∀ t, p (G.1.ge t) ∈ s)

def colorCube (p : L → X) (F : cube L) : X :=
  coneWeightedSum (steps F) (stepWt F) p

namespace MapsCube

variable [CAT0Cone X] {p : L → X}

omit [CutOK L] in
lemma spec (h : MapsCube p) {F : cube L} {s : Set X} (hs : Plain s)
    (hF : ∀ t, p (F.1.ge t) ∈ s) :
    IsConeWeightedSum (steps F) (stepWt F) p (colorCube p F) ∧ colorCube p F ∈ s ∧
    ∀ z ∈ s, pairing (colorCube p F) z = ∑ x ∈ steps F, stepWt F x * pairing (p x) z :=
  hs.sum (fun _ ↦ measureReal_nonneg) fun x hx ↦ by
    obtain ⟨_, rfl⟩ := (mem_steps (h.finite F) _).mp hx
    exact hF _

lemma pair_tag (h : MapsCube p) (x : L) (F : cube L) :
    pairing (p x) (colorCube p F) = pairing (.ind x) F.1 := by
  obtain ⟨s, hs, hx, hF⟩ := h.joint (tag x) F
  have m : p x ∈ s := by
    have t := hx 1
    change p ((Score.ind x).ge _) ∈ s at t
    simpa [not_le.mpr (zero_lt_one (α := ℝ))] using t
  rw [pairing_comm, (h.spec hs hF).2.2 _ m, pair_cube_steps (h.finite F)]
  exact Finset.sum_congr rfl fun y _ ↦ by
    rw [pairing_comm, h.pair, Score2.pairing_eq, Score2.toScore_ind, Score2.toScore_ind,
      Score.ind_pair_ind]

lemma pairing_cube (h : MapsCube p) (F G : cube L) :
    pairing (colorCube p F) (colorCube p G) = pairing F.1 G.1 := by
  obtain ⟨s, hs, hF, hG⟩ := h.joint F G
  rw [(h.spec hs hF).2.2 _ (h.spec hs hG).2.1, pairing_comm, pair_cube_steps (h.finite F)]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [h.pair_tag, pairing_comm]

lemma isometry (h : MapsCube p) : Isometry (colorCube p) := by
  refine Isometry.of_dist_eq fun F G ↦ ?_
  change dist _ _ = dist F.1 G.1
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_sq_eq, dist_sq_eq F.1 G.1, ← pairing_self, ← pairing_self, h.pairing_cube,
    h.pairing_cube, h.pairing_cube, pairing_self, pairing_self]

lemma color_tag (h : MapsCube p) (x : L) : colorCube p (tag x) = p x := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff, dist_sq_eq, ← pairing_self, ← pairing_self,
    h.pairing_cube, h.pair, pairing_comm (colorCube ..), h.pair_tag]
  change pairing (Score2.ind x) (Score2.ind x) + _ - 2 * pairing _ (Score2.ind x) = _
  rw [Score2.pairing_eq, Score2.toScore_ind, Score.ind_pair_ind]
  ring

omit [CutOK L] in
lemma fixed (h : MapsCube p) {f : X → X} (hf : ConeContraction f) {F : cube L}
    (hF : ∀ t, f (p (F.1.ge t)) = p (F.1.ge t)) :
    f (colorCube p F) = colorCube p F := by
  obtain ⟨s, hs, hx, -⟩ := h.joint F F
  obtain ⟨hb,-⟩ := h.spec hs hx
  have e (x) (hx : x ∈ steps F) : f (p x) = p x := by
    obtain ⟨t,rfl⟩ := (mem_steps (h.finite F) _).mp hx
    exact hF t
  have w (z) : ∑ x ∈ steps F, stepWt F x * pairing (f (p x)) z =
      ∑ x ∈ steps F, stepWt F x * pairing (p x) z :=
    Finset.sum_congr rfl fun x hx ↦ by rw [e x hx]
  exact hf.coneSum_eq (fun x hx ↦ by rw [e x hx]) hb
    ⟨hb.1, fun z ↦ (w z).trans_le (hb.2 z), (w _).trans hb.3⟩ rfl

end MapsCube
end OAI.NumberTheory.Langlands.WeightMonodromy.Twin
