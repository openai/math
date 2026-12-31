module

public import OAI.NumberTheory.Langlands.PicardLoc
public import OAI.NumberTheory.Langlands.GlobalPull
public import OAI.NumberTheory.Langlands.GlobalLocalization

import OAI.NumberTheory.Langlands.MotionRational

/-!
# The map to the absolute Weil group

P2 `fc:picard:theorem`, nonabelian part. `HasWeilMap` is an existence
and uniqueness statement for the Weil map lifting the Picard family;
there is no distinguished choice among conjugates.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open GlobalLanglandsGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
  {P : MotionHom K GlobalWeilCompact}

/-- Compatibility of a map to the Weil group at all finite-place stabilizers. -/
def WeilAtProlongations [Stabilizers K] [StabProjection K]
    (P : MotionHom K GlobalWeilCompact) : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F} {v : FinPlace F}
    (Q : Prolong K ι v),
    ∃ l, IsWeilLocalization ι v Q.loc l ∧ ∀ z : Q.D, l (Q.toWeil z) = P.homF ι z

theorem WeilAtProlongations.isPicardMap [Stabilizers K] [StabProjection K]
    (h : WeilAtProlongations P) : IsPicardMap (P.pullWeil ι) := by
  intro v Q z
  obtain ⟨l, hl, he⟩ := h Q
  rw [MotionHom.pullWeil_apply, ← he]
  exact hl.classArith_apply _

variable [HasPicard K]

/-- A lift of all the Picard maps. -/
structure IsWeilMap (P : MotionHom K GlobalWeilCompact) : Prop where
  pullWeil {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) :
    P.pullWeil ι = picard K ι

/-- The existence and uniqueness result, abstracted from a tower. -/
class HasWeilMap (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasPicard K]
    [Stabilizers K] [StabProjection K] : Prop where
  exists_map : ∃ P : MotionHom K GlobalWeilCompact, IsWeilMap P
  conjugate {P Q : MotionHom K GlobalWeilCompact} (hp : IsWeilMap P) (hq : IsWeilMap Q) :
    ∃ w, TimeGroup.gal _ w = 1 ∧ ∀ x, P.hom x = w * Q.hom x * w⁻¹
  localize {P : MotionHom K GlobalWeilCompact} (hp : IsWeilMap P) :
    WeilAtProlongations P
  onto {P : MotionHom K GlobalWeilCompact} (hp : IsWeilMap P) :
    Function.Surjective P.hom

namespace IsWeilMap

variable (hp : IsWeilMap P)
include hp

theorem classArith_homF (z : ZF K ι) :
    GW.classArith ι (P.homF ι z) = picard K ι z :=
  DFunLike.congr_fun (hp.pullWeil ι) z

theorem classGeom_homF (z : ZF K ι) :
    GW.classGeom ι (P.homF ι z) = picardGeom K ι z := by
  rw [GW.classGeom_apply, picardGeom_apply, hp.classArith_homF]

theorem time_homF [GlobalWeilLaws] [Picard K] (z : ZF K ι) :
    (P.homF ι z).1 = z.1 := by
  rw [← GlobalWeilLaws.time_classArith, hp.classArith_homF, Picard.time]

theorem time [GlobalWeilLaws] [Picard K] (z : TimeGroup K) : (P.hom z).1 = z.1 := by
  obtain ⟨z, rfl⟩ := ZF.subtype_surjective K (.id ℚ) z
  rw [← P.subtype_homF]
  exact hp.time_homF _ _

theorem central [GlobalWeilLaws] [PicardLaws K] (s : Multiplicative ℝ →ₜ* TimeGroup K)
    (hc : ∀ t, s t ∈ Subgroup.center (TimeGroup K))
    (ht : ∀ t, (s t).1 = t) (t : Multiplicative ℝ) :
    P.hom (s t) = (t, 1) := by
  apply div_eq_one.mp
  apply GlobalWeilLaws.model.separates
  intro E _ _ _ ι
  obtain ⟨z, hz, hz'⟩ := PicardLaws.central ι s hc ht t
  refine ⟨P.homF ι z / (t, 1), ?_, ?_⟩
  · rw [map_div, P.subtype_homF, hz]
    rfl
  · change GW.classArith ι _ = _
    rw [map_div, hp.classArith_homF, hz', GlobalWeilLaws.classArith_time, div_self']

theorem split [GlobalWeilLaws] [PicardLaws K] (t : Multiplicative ℝ) : P.hom (t, 1) = (t, 1) :=
  hp.central (ContinuousMonoidHom.inl _ _)
    (fun _ => Subgroup.mem_center_iff.mpr fun z => Prod.ext (mul_comm ..)
      ((mul_one z.2).trans (one_mul _).symm))
    (fun _ => rfl) t

theorem split_homF [GlobalWeilLaws] [PicardLaws K] (t : Multiplicative ℝ) :
    P.homF ι (t, 1) = (t, 1) := by
  apply ZF.subtype_injective
  rw [P.subtype_homF]
  exact hp.split t

variable [Stabilizers K] [StabProjection K] [HasWeilMap K]

theorem surjective : Function.Surjective P.hom :=
  HasWeilMap.onto hp

theorem homF_surjective : Function.Surjective (P.homF ι) :=
  P.homF_surjective ι hp.surjective

theorem localize : WeilAtProlongations P :=
  HasWeilMap.localize hp

end IsWeilMap

theorem WeilAtProlongations.isWeilMap [Stabilizers K] [StabProjection K]
    [PrimeDistribution K] [PicardLoc K] (h : WeilAtProlongations P) : IsWeilMap P :=
  ⟨fun ι => (h.isPicardMap ι).unique (PicardLoc.isPicardMap ι)⟩

end OAI.NumberTheory.Langlands
