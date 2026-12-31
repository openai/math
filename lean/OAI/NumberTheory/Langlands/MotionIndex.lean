module

public import OAI.NumberTheory.Langlands.MotionArc.ArcProperties
public import OAI.NumberTheory.Langlands.ClosureHom.Correspondence

/-! Indices of field groups. -/

public section

namespace OAI.NumberTheory.Langlands

open Langlands

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {ι : ClosureHom ℚ F} {ι' : ClosureHom ℚ E}

lemma MotionArc.range_mapK (a : MotionArc K ι ι') :
    a.mapK.toMonoidHom.range =
      a.f.range.comap (KF.gal K ι).toMonoidHom :=
  Subgroup.ext a.mem_range_mapK

lemma MotionArc.index_mapK (a : MotionArc K ι ι') :
    a.mapK.toMonoidHom.range.index = a.f.base.degree := by
  rw [a.range_mapK, Subgroup.index_comap_of_surjective _ (show
    Function.Surjective (KF.gal K ι).toMonoidHom from KF.gal_surjective K ι)]
  exact a.f.index_range a.f.finite

lemma MotionArc.index_map (a : MotionArc K ι ι') :
    a.map.toMonoidHom.range.index = a.f.base.degree :=
  (TimeGroup.index_range_map a.mapK).trans a.index_mapK

variable (K ι)

lemma KF.index : (KF K ι).toSubgroup.index = Module.finrank ℚ F := by
  have : (KF K ι).toSubgroup = ι.range.comap (GalCompact.gal K).toMonoidHom :=
    Subgroup.ext (mem_KF K ι)
  rw [this, Subgroup.index_comap_of_surjective _ (show
    Function.Surjective (GalCompact.gal K).toMonoidHom from GalCompact.gal_surjective K),
    ι.index_range ι.finite, Subsingleton.elim ι.base (algebraMap ℚ F),
    RingHom.degree_algebraMap]

lemma KF.index_subtype :
    (KF.subtype K ι).toMonoidHom.range.index = Module.finrank ℚ F := by
  change (KF K ι).toSubgroup.subtype.range.index = _
  rw [Subgroup.range_subtype, KF.index]

lemma ZF.index_subtype :
    (ZF.subtype K ι).toMonoidHom.range.index = Module.finrank ℚ F :=
  (TimeGroup.index_range_map (KF.subtype K ι)).trans (KF.index_subtype K ι)

end OAI.NumberTheory.Langlands
