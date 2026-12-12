module

public import OAI.NumberTheory.Transcendence.Deep.Et.Continuity
public import OAI.NumberTheory.Transcendence.Geo.Limit.BasicFacts
import OAI.NumberTheory.Transcendence.Geo.Limit.Spectral
import OAI.NumberTheory.Transcendence.Geo.Topos.SchemeApprox

/-! # Coherence of étale site limits

Applies the over-site coherence criterion, using scheme approximation.
-/

public section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory AlgebraicGeometry Spread

lemma EtSite.covers_iff_center {X : Scheme.{0}} {ι : Type*}
    {U : X.EtChart} {V : ι → X.EtChart} (f : ∀ i, V i ⟶ U) (p : X.GeomPt) :
    OverChart.Covers f p ↔ p.center ∉ U.hom '' (⋃ i, Set.range (f i).left)ᶜ := by
  erw [OverChart.covers_iff]
  simp only [OverPoint.nonempty_lift_iff]
  constructor
  · rintro h ⟨x, hx, e⟩
    obtain ⟨t,rfl⟩ := p.exists_lift_of_center U.hom x e
    exact hx (Set.mem_iUnion.mpr (h t))
  · intro h t
    exact Set.mem_iUnion.mp (by_contra fun e => h ⟨_, e, t.apply_center_up⟩)

open Topology

lemma EtSite.bad_constructible {X : Scheme.{0}} [CompactSpace X] [QuasiSeparatedSpace X]
    {ι : Type*} [Finite ι] {U : X.EtChart} {V : ι → X.EtChart}
    (f : ∀ i, V i ⟶ U) (hu : IsFP U.hom) (hv : ∀ i, IsFP (V i).hom) :
    IsConstructible (U.hom '' (⋃ i, Set.range (f i).left)ᶜ) := by
  have : CompactSpace U.left := (quasiCompact_iff_compactSpace U.hom).mp inferInstance
  have : QuasiSeparatedSpace U.left :=
    (quasiSeparated_iff_quasiSeparatedSpace U.hom).mp inferInstance
  refine U.hom.isConstructible_image ((IsConstructible.iUnion fun i => ?_).compl)
  have : CompactSpace (V i).left :=
    (quasiCompact_iff_compactSpace (V i).hom).mp inferInstance
  rw [← Set.image_univ]
  exact (f i).left.isConstructible_image .univ

theorem EtCoherence.assemblyStep [BasicFacts.{0}] : EtCoherence where
  coherent X _ := by
    change (OverTower.ofCone @Etale EtField.sp X.cone).tower.Coherent
    refine OverTower.coherent_of_cone (Q := @IsFP)
      (fun i => EtSite.denseCharts (X.obj i)) (EtSite.denseCharts (X.obj ⊤))
      (EtSite.compactCharts (X.obj ⊤)) (X.approximates @Etale) ?_
    intro i U hu n V hv f h
    change ∀ p : (X.obj ⊤).GeomPt, OverChart.Covers f (p.push (X.map le_top)) at h
    let bad : Set (X.obj i) := U.hom '' (⋃ k, Set.range (f k).left)ᶜ
    have he : X.map le_top ⁻¹' bad = (∅ : Set (X.obj ⊤)) := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x
      obtain ⟨p,rfl⟩ := OverPoint.center_surjective x
      exact (EtSite.covers_iff_center _ _).mp (h p)
    obtain ⟨j,hj,e,k⟩ := ((eventually_ge_stages i.property).and
      (X.eventually_preimage_empty i.property
        (Tower.patchClosed (EtSite.bad_constructible (X := X.obj i) f hu hv)) he)).exists_stage
    refine ⟨⟨j,hj⟩, e, fun p => (EtSite.covers_iff_center f _).mpr ?_⟩
    exact Set.eq_empty_iff_forall_notMem.mp (k e) p.center

end OAI.NumberTheory.Transcendence
