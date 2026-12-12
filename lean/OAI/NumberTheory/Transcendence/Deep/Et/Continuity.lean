module

public import OAI.NumberTheory.Transcendence.Deep.Et.Cohom
public import OAI.NumberTheory.Transcendence.Geo.Topos.OverTower
public import OAI.NumberTheory.Transcendence.Geo.Topos.Continuity
public import OAI.NumberTheory.Transcendence.Geo.Limit.Defs
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# Continuity for the étale site

* Compactness on qcqs schemes, thus `EtSite.cohCompactSite` (assuming the
  general cohomological continuity principle for coherent sites).
* `EtCoherence` (assembly input): for good towers of schemes, the induced
  tower of sites is coherent.
* Consequence (`Et.isHColim`): étale cohomology with constant coefficients
  of the limit is colimit of the cohomologies of the stages.
-/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence
open Spread

universe u v
variable {X : Scheme.{0}}

namespace EtSite

lemma covers_all_iff {ι : Type*} {U : X.EtChart} {V : ι → X.EtChart}
    (f : ∀ i, V i ⟶ U) :
    (∀ p : X.GeomPt, OverChart.Covers f p) ↔
      ∀ y : U.left, ∃ i, y ∈ Set.range (f i).left := by
  erw [OverChart.covers_all_iff]
  simp only [OverPoint.nonempty_lift_iff]
  symm; exact OverPoint.center_surjective.forall

lemma compact_yon (U : X.EtChart) [CompactSpace U.left] :
    ((EtSite X).yon U).Compact := by
  rw [Site.compact_yon_iff]
  intro ι V f h
  have H := (covers_all_iff f).mp h
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun i => Set.range (f i).left)
    (fun i => (f i).left.isOpenMap.isOpen_range)
    (fun y _ => Set.mem_iUnion.mpr (H y))
  let e := (Fintype.equivFin s).symm
  let g := fun i => (e i).val
  refine ⟨_, g, (covers_all_iff (fun i => f (g i))).mpr (fun y => ?_)⟩
  obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
  exact ⟨e.symm ⟨i, hi⟩, by unfold g; rw [Equiv.apply_symm_apply]; exact hx⟩

lemma denseCharts (X : Scheme.{0}) [QuasiSeparatedSpace X] :
    OverSite.DenseCharts @Etale EtField.sp @IsFP X := by
  intro U p x
  obtain ⟨i, h⟩ := U.left.affineCover.exists_eq x.up.center
  obtain ⟨y⟩ := (x.up.nonempty_lift_iff _).mpr h
  exact ⟨Scheme.EtChart.of (U.left.affineCover.f i ≫ U.hom), ⟨_, rfl⟩,
    ⟨y.hom, by change _ ≫ _ ≫ U.hom = _; rw [← Category.assoc, y.fac]; exact x.fac⟩,
    show IsFP (_ ≫ _) from {}, OverPoint.Lift.ext y.fac⟩

lemma compactCharts (X : Scheme.{0}) [QuasiSeparatedSpace X] [CompactSpace X] :
    OverSite.CompactCharts @Etale EtField.sp @IsFP X := by
  intro U h
  have : CompactSpace U.left := (quasiCompact_iff_compactSpace U.hom).mp inferInstance
  exact compact_yon U

lemma coherent_const (X : Scheme.{0}) [QuasiSeparatedSpace X] [CompactSpace X]
    (I : Type*) [Preorder I] [IsDirectedOrder I] :
    (SiteTower.const I (EtSite X)).Coherent :=
  OverTower.coherent_const I (denseCharts X) (compactCharts X)

lemma cohCompactSite [SiteTower.Continuity.{1,1,u,v,v}]
    (X : Scheme.{0}) [QuasiSeparatedSpace X] [CompactSpace X] :
    CohCompactSite.{1,u,v} (EtSite X) :=
  SiteTower.Continuity.cohCompactSite (fun I _ _ _ => coherent_const X I)

end EtSite

variable {I : Type} [Preorder I] [OrderTop I]

abbrev Spread.Tower.et (T : Tower I) : SiteTower (Stage I) where
  obj i := EtSite (T.obj i)
  tip := EtSite (T.obj ⊤)
  step h := EtSite.map (T.map h)
  proj _ := EtSite.map (T.map le_top)
  step_refl i := by rw [T.map_refl, EtSite.map_id]
  step_trans _ _ := by rw [← EtSite.map_comp, T.map_comp]
  step_proj _ := by rw [← EtSite.map_comp, T.map_comp]

/-- Coherence of étale sites in a good tower. -/
class EtCoherence : Prop where
  coherent {I : Type} [Preorder I] [OrderTop I] [Stages I]
    (T : Tower I) (h : T.Good) : T.et.Coherent

variable [Stages I]

lemma Spread.Tower.continuous_et [EtCoherence] [SiteTower.Continuity.{1,1,0,u,v}]
    (T : Tower I) [T.Good] :
    SiteTower.IsContinuous.{1,1,0,u,v} T.et :=
  SiteTower.Continuity.continuous (EtCoherence.coherent T inferInstance)

namespace Et

lemma isHColim [EtCoherence] [SiteTower.Continuity.{1,1,0,u,u}]
    (T : Tower I) [T.Good] (A : Type u) [AddCommGroup A] :
    Cx.IsHColim (X := fun i : Stage I => cochain A (T.obj i))
      (fun _ _ h => pull A (T.map h))
      (fun _ => pull A (T.map le_top)) :=
  T.continuous_et.const_id (Cx.single 0 A) 0 Cx.single.isGE

end Et
end OAI.NumberTheory.Transcendence
