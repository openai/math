module

public import Mathlib.Analysis.Complex.Circle
public import OAI.NumberTheory.Langlands.PicardLoc
public import OAI.NumberTheory.Langlands.GlobalLocalization
public import OAI.NumberTheory.Langlands.LocalReciprocity.Reciprocity

import OAI.NumberTheory.Langlands.NormOneIdeleClassCompactness
import OAI.NumberTheory.Langlands.ProlongExists
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.MulHaarFinite

/-!
# Idelic maps from character realizations

Existence when all characters are realized. Along with uniqueness,
they preserve time, are surjective and proper and functorial under field
extensions.

Uses local reciprocity. For norm functoriality uses also the global
localization law on Weil groups.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open Set Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {ι : ClosureHom ℚ F} {ι' : ClosureHom ℚ E}
  {v : FinPlace F} {w : FinPlace E}

/-- A local arc below a given finite-place prolongation. -/
theorem LocalArc.exists_below_fin (R : Prolong K ι' w) (a : MotionArc K ι ι') :
    ∃ (v : FinPlace F) (Q : Prolong K ι v) (b : LocalArc Q R),
      b.a = a ∧ ((1, a.k) : TimeGroup K) • R.pt = Q.pt := by
  let x := ((1, a.k) : TimeGroup K) • R.pt
  generalize hv : x.place ι = v
  obtain ⟨Q, he⟩ := Prolong.exists_pt ι v x hv
  obtain ⟨b, hb⟩ := LocalArc.exists_carries (P := Q) (Q := R) a (PlacePt.mem_transport _ he.symm)
  cases v with
  | finite v => exact ⟨v, Q, b, hb, he.symm⟩
  | infinite _ => cases b.restrict

variable [StabProjection K]

section Transport

variable [WeilLocalization] [GlobalWeilLaws]

theorem LocalArc.locClass_map {Q : Prolong K ι v} {R : Prolong K ι' w} (b : LocalArc Q R)
    (z : R.D) :
    Q.locClass (b.map z) = IdeleClass.norm b.a.f.base (R.locClass z) := by
  obtain ⟨l, hl⟩ := WeilLocalization.exists_loc ι v Q.loc Q.loc_base
  obtain ⟨a, ha⟩ := MotionArc.exists_arc GlobalWeilCompact ι ι' b.a.f
  obtain ⟨r, hr, he⟩ := hl.restrict a w R.loc R.loc_base b.g b.continuous
    (by rw [ha]; exact b.square)
  rw [Q.locClass_apply, R.locClass_apply, ← hl.classArith_apply,
    ← IsWeilLocalization.classArith_apply hr, b.toWeil_map, ← he,
    GlobalWeilLaws.classArith_map, ha]

/-- Realizations pull back along extensions of fields, including field transport. -/
theorem PicardRealizes.norm {A : Type*} [Group A] [TopologicalSpace A]
    {η : IdeleClass F →ₜ* A} {f : ZF K ι →ₜ* A}
    (hf : PicardRealizes η f) (a : MotionArc K ι ι') :
    PicardRealizes (η.comp (IdeleClass.norm a.f.base)) (f.comp a.map) := by
  intro w R z
  obtain ⟨v, Q, b, rfl, -⟩ := LocalArc.exists_below_fin R a
  change f (b.a.map z) = η (IdeleClass.norm b.a.f.base (R.locClass z))
  rw [← b.coe_map, hf Q, b.locClass_map]

theorem IsPicardMap.map [PrimeDistribution K] {f : ZF K ι →ₜ* IdeleClass F}
    {g : ZF K ι' →ₜ* IdeleClass E} (hf : IsPicardMap f) (hg : IsPicardMap g)
    (a : MotionArc K ι ι') (z : ZF K ι') :
    f (a.map z) = IdeleClass.norm a.f.base (g z) := by
  have h : PicardRealizes (IdeleClass.norm a.f.base) (f.comp a.map) :=
    PicardRealizes.norm hf a
  exact DFunLike.congr_fun (h.unique (hg.comp _)) z

end Transport

variable [LocalReciprocity]

theorem Prolong.time_locClass (Q : Prolong K ι v) (z : Q.D) :
    IdeleClass.time F (Q.locClass z) = Q.time z := by
  rw [Q.locClass_apply, IdeleClass.time_single, LocalReciprocity.localTime_classArith,
    Q.ntime_toWeil]

theorem Prolong.range_locClass (Q : Prolong K ι v) :
    range Q.locClass = range (IdeleClass.single v) := by
  apply Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    exact ⟨_, (Q.locClass_apply z).symm⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨w, rfl⟩ := LocalReciprocity.surjective_classArith _ x
    obtain ⟨z, rfl⟩ := Q.toWeil_surjective w
    exact ⟨z, Q.locClass_apply z⟩

open GlobalLanglandsGroup

theorem PicardLoc.picardFinite [HasPicard K] [PicardLoc K] :
    PicardFinite K := by
  constructor
  intro F _ _ ι v x hx t
  obtain ⟨Q, rfl⟩ := Prolong.exists_pt ι v x hx
  have htime (z : Q.D) (a : v.Compˣ) (h : Q.locClass z = IdeleClass.single v a) :
      (Q.time z).toAdd = ordInt a.val * Real.log v.q := by
    rw [← Q.time_locClass, h, IdeleClass.time_single, localTime_na, FinPlace.resCard_comp]
  apply Subset.antisymm
  · rintro _ ⟨y, ⟨hy, rfl⟩, rfl⟩
    let z : Q.D := ⟨y, hy⟩
    obtain ⟨a, ha⟩ := Q.range_locClass.le (mem_range_self z)
    exact ⟨a, (htime _ _ ha.symm).symm, ha.trans (Q.picard_apply z).symm⟩
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨z, hz⟩ := Q.range_locClass.ge (mem_range_self a)
    exact ⟨z, ⟨z.2, (htime _ _ hz).trans ha⟩, (Q.picard_apply z).trans hz⟩

variable [PrimeDistribution K]

/-- Remaining standard inputs about idèle classes. -/
class PicardInputs : Prop where
  finite_places_dense {F : Type} [Field F] [NumberField F] (S : Subgroup (IdeleClass F))
    (hc : IsClosed (S : Set (IdeleClass F)))
    (hs : ∀ v : FinPlace F, range (IdeleClass.single v.toPlace) ⊆ (S : Set (IdeleClass F))) :
    S = ⊤
  separates {F : Type} [Field F] [NumberField F] (x y : IdeleClass F)
    (h : ∀ η : IdeleClass F →ₜ* Circle, η x = η y) :
    x = y
  rat_disconnected : TotallyDisconnectedSpace (IdeleClass.modOne ℚ)

namespace IsPicardMap

variable {f : ZF K ι →ₜ* IdeleClass F} (hf : IsPicardMap f)
include hf

theorem time (z : ZF K ι) : IdeleClass.time F (f z) = z.1 := by
  have h : (IdeleClass.time F).comp f = ContinuousMonoidHom.fst _ _ := by
    refine eq_of_eqOn_prolong fun v Q z => ?_
    change IdeleClass.time F (f z) = Q.time z
    rw [hf.apply Q, Q.time_locClass]
  exact DFunLike.congr_fun h z

theorem isProperMap : IsProperMap f := by
  apply isProperMap_of_comp_of_t2 (map_continuous f) (map_continuous (IdeleClass.time F))
  rw [show _ ∘ _ = Prod.fst from funext hf.time]
  exact isProperMap_fst_of_compactSpace

theorem surjective [PicardInputs] : Surjective f := by
  have hr := PicardInputs.finite_places_dense f.toMonoidHom.range
    hf.isProperMap.isClosedMap.isClosed_range (fun v => by
      let Q := Prolong.std K ι v
      rw [← Q.range_locClass]
      rintro _ ⟨z, rfl⟩
      exact ⟨z, hf.apply Q z⟩)
  intro x
  exact show x ∈ f.toMonoidHom.range from hr.symm ▸ trivial

end IsPicardMap

variable (K ι)

/-- Recover a full local class map from realizing all unitary characters. -/
theorem exists_isPicardMap [PicardInputs]
    (h : ∀ η : IdeleClass F →ₜ* Circle, ∃ f : ZF K ι →ₜ* Circle, PicardRealizes η f) :
    ∃ f : ZF K ι →ₜ* IdeleClass F, IsPicardMap f := by
  choose c hc using h
  obtain ⟨f, hf⟩ := lift_family_of_frobs
    (IdeleClass.time F) (IdeleClass.isProperMap_time F)
    (fun η : IdeleClass F →ₜ* Circle => η)
    (fun x y _ => PicardInputs.separates x y)
    (ContinuousMonoidHom.fst _ _) c
    (Filter.Eventually.of_forall fun v y hy => by
      obtain ⟨Q, hQ⟩ := exists_prolong_of_mem_placeSlice hy
      let z : Q.D := ⟨y, hQ⟩
      exact ⟨_, Q.time_locClass z, fun η => (hc η Q z).symm⟩)
  refine ⟨f, fun v Q z => PicardInputs.separates _ _ fun η => ?_⟩
  exact ((hf z).2 η).trans (hc η Q z)

end OAI.NumberTheory.Langlands
