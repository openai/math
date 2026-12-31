module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Genuine
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocPlaced.Placed
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSM1.SM1
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocCompatible.Compatible
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocPicard.Loc
public import OAI.NumberTheory.Langlands.FullLocalPicard.Picard
public import OAI.NumberTheory.Langlands.Param.ParamGood
import OAI.NumberTheory.Langlands.Good
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Hits

/-! # Localization properties from P2 full local data, after genuineness -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open _root_.NumberField

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [FullLocal K] [FullLocalBasic K] [GenuineWeil K]

theorem locCompatible : LocCompatible K where
  time_fin ι v := (Prolong.std K ι v).time_genuineLocFin
  time_inf ι v := (Prolong.std K ι v).time_locInf
  gal_fin ι v l hl := by
    let P := Prolong.std K ι v
    obtain ⟨s, e⟩ := l.exists_auto P.loc (hl.trans P.loc_base.symm)
    refine ⟨s⁻¹, fun x ↦ (P.gal_genuineLocFin x).trans ?_⟩
    rw [← e, ClosureHom.comp_galMap_apply, ClosureHom.auto_galMap_apply, inv_inv]
  gal_inf ι v l hl := by
    let P := Prolong.std K ι v
    obtain ⟨s, e⟩ := l.exists_auto P.loc (hl.trans P.loc_base.symm)
    refine ⟨s⁻¹, fun x ↦ (P.gal_locInf x).trans ?_⟩
    rw [← e, ClosureHom.comp_galMap_apply, ClosureHom.auto_galMap_apply, inv_inv]

theorem locPlaced : LocPlaced K where
  fin ι v :=
    let P := Prolong.std K ι v
    ⟨_, P.place, P.genuineLocFin_mem⟩
  inf ι v :=
    let P := Prolong.std K ι v
    ⟨_, P.place, P.locInf_mem⟩
  aFrob_mem ι v := by
    let P := Prolong.std K ι v
    rw [aFrob, locFin_def]
    refine ⟨?_, _, P.place, P.genuineLocFin_mem _⟩
    rw [P.time_genuineLocFin, LocalWeil.ntime_apply_na, ← LocalWeil.deg_eq,
      WeilDegree.deg_frob, FinPlace.resCard_comp, Int.cast_one, one_mul]

theorem locPicard [HasPicard K] [FullLocalPicard K] : LocPicard K where
  fin ι v x := by
    rw [locFin_def, Prolong.genuineLocFin_apply, picardGeom_apply, FullLocalPicard.picard_fin,
      Prolong.proj_projEquiv_symm, LocalWeil.classGeom_apply, map_inv]
  inf ι v x := by
    rw [locInf_def, picardGeom_apply, FullLocalPicard.picard_inf,
      LocalWeil.classGeom_apply, map_inv]

variable {K} in
theorem unramified_locFin {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    (P : Param (ZF K ι)) (v : FinPlace F) :
    (P.locFin v).Unramified ↔ P.GoodAt v := by
  let Q := Prolong.std K ι v
  refine P.unramified_iff_of_presentation Q _ Q.range_genuineLocFin fun x ↦ ?_
  rw [locFin_def, Q.time_genuineLocFin]
  change (LocalWeil.ntime _ x.1).toAdd = 0 ↔ _
  rw [LocalWeil.ntime_apply_na, FinPlace.resCard_comp, ← LocalWeil.deg_eq]
  have hv : 0 < Real.log v.q := Real.log_pos (by exact_mod_cast v.one_lt_q)
  simp [hv.ne']

theorem locSM1 [PrimeDistribution K] : LocSM1 K where
  unram P := P.eventually_goodAt.mono fun v ↦ (unramified_locFin P v).mpr
  hits ι _ hS :=
    letI := locPlaced K
    hits K ι hS

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
