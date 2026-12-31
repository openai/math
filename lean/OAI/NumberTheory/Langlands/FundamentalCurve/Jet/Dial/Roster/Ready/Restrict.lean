module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Mask
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Band
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Cleaves
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Ready.RigReady
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic

/-!
# Restricting masks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac

namespace Roster

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {ι : Type} [Fintype ι]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {r : Roster P L G ι} {B C : Box L}

namespace Ready

variable (h : r.Ready)
include h
variable [LengthComplete R.G] {E F : Set (TimeGroup G)}
variable (le : C ≤ B) {w : ℝ}
include le

lemma facet_push (w f) :
    (r.restrict B C w).push (r.facet B w f) = r.facet C w f := by
  rw [facet, facet, (r.restrict_has B C w).push]
  exact congrArg _ (funext fun i =>
    (h.phase i).label.slot_res_push (h.phase i).tape _ le _)

lemma ker (age : C.age = B.age) (w) :
    (r.restrict B C w).ker = r.mask B w (band C)ᶜ := by
  rw [r.mask_eq _ _ (meas_band _).compl, facet, (r.restrict_has B C w).ker]
  simp only [compl_compl, crop_band le age]
  exact congrArg _ (funext fun i =>
    ((h.phase i).label.slot_profile (h.phase i).tape _ le).symm)

lemma mask_push (e : MeasurableSet E) (w) :
    (r.restrict B C w).push (r.mask B w E) = r.mask C w E := by
  rw [r.mask_eq _ _ e, h.facet_push le, ← h.facet_clip, r.mask_eq _ _ e]
  congr 1
  funext
  ext z
  by_cases hz : z ∈ Eᶜ
  · rw [Profile.inf_apply, Profile.coe_restrict, Profile.coe_restrict,
      Set.indicator_of_mem hz, Set.indicator_of_mem hz]
    exact inf_eq_right.mpr (Box.profile_mono le z)
  · simp only [Profile.inf_apply, Profile.coe_restrict, Set.indicator_of_notMem hz]
    exact inf_eq_left.mpr (C.profile.nonneg_apply _)

variable {U : (r.S B w).Cut}

lemma restrict_cleaves (x : r.Splits B w U) (e : MeasurableSet E) :
    Cleaves (r.restrict B C w).push U (r.mask B w E) (r.mask B w Eᶜ)
      (r.mask C w E) (r.mask C w Eᶜ) :=
  .map (x E e) (h.mask_compl C w e).disjoint (Mor.push_mono _) (Mor.push_sup _)
    (h.mask_push le e w).le (h.mask_push le e.compl w).le

lemma restrict_split (x : r.Splits B w U) :
    r.Splits C w ((r.restrict B C w).push U) :=
  fun _ e => (h.restrict_cleaves le x e).split

lemma restrict_stable {V} (x : r.Stable B V) :
    r.Stable C (fun w => (r.restrict B C w).push (V w)) where
  splits w := h.restrict_split le (x.splits w)
  rad hp hw := by rw [← Mor.seq_push, ← h.restrict_comm le hp hw, Mor.seq_push, x.rad hp hw]

end Ready

end Roster

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
