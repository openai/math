module

import all OAI.AlgebraicGeometry.EtalePathTransport
public import OAI.AlgebraicGeometry.EtalePathTransport
import all OAI.AlgebraicGeometry.LisseRepresentation
import OAI.NumberTheory.Transcendence.MixedTate.Transfers.Orbit

/-!
# OAI.NumberTheory.Transcendence.PeriodSystems on reducible schemes

Adapted (including close adaptations) from OAI.NumberTheory.Transcendence.IteratedPeriods OAI.NumberTheory.Transcendence.PeriodSystems and Spectacles,
reusing those files extensively (including private names). Gluing strategy
and ancestry as there, changing to a connected affine basis on a locally
Noetherian scheme. Cf. `open_cc`, `trim_connected` in
PeriodRelations.Six.ProbeRefineBridge, Analytic.RiemannExistence, and Orbit.connected
(in MixedTate.Transfers.Orbit) for related opens.

For the directed cover instances, very short modified adaptation
also from Mathlib AlgebraicGeometry/Cover/Directed (its notice):

```
Copyright (c) 2025 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
```

Only take the path properties we need here.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodLemmas.SchemePaths

open _root_.AlgebraicGeometry CategoryTheory Site
open EtSite OverPoint
open OAI.AlgebraicGeometry.EtalePath OAI.AlgebraicGeometry.LisseRepresentation

variable {X : Scheme.{0}}

section Basis

open TopologicalSpace

def ccBasis (X : Scheme.{0}) : Set X.Opens :=
  {U | IsAffine (U : Scheme) ∧ ConnectedSpace (U : Scheme)}

variable (X) [IsLocallyNoetherian X]

lemma basis : Opens.IsBasis (ccBasis X) := by
  rw [Opens.isBasis_iff_nbhd]
  intro U x hx
  obtain ⟨V, hf, hxV, le⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
  have : IsAffine (V : Scheme) := hf
  change X.Opens at V
  have : AlgebraicGeometry.IsNoetherian (V : Scheme) := ⟨⟩
  let x' : (V : Scheme) := ⟨x, hxV⟩
  let W : (V : Scheme).Opens :=
    ⟨connectedComponent x', OAI.NumberTheory.Transcendence.MixedTate.Transfers.RH.connectedComponent_open _⟩
  have : IsClosedImmersion W.ι :=
    .of_isPreimmersion _ (W.range_ι ▸ isClosed_connectedComponent)
  have hw : IsAffineOpen W := isAffine_of_isAffineHom W.ι
  refine ⟨V.ι ''ᵁ W,
    ⟨hw.image_of_isOpenImmersion V.ι,
      isConnected_iff_connectedSpace.mp
        (isConnected_connectedComponent.image V.ι V.ι.continuous.continuousOn)⟩,
    ⟨x', mem_connectedComponent, rfl⟩, ?_⟩
  rintro _ ⟨y, -, rfl⟩
  exact le y.property

def cover := X.openCoverOfIsOpenCover _ (basis X).isOpenCover

lemma range (i : (cover X).I₀) : ((cover X).f i).opensRange = i.1 :=
  Scheme.Opens.opensRange_ι _

lemma cover_prop (i : (cover X).I₀) :
    IsAffine ((cover X).X i) ∧ ConnectedSpace ((cover X).X i) :=
  i.2

-- As with Mathlib's directedAffineCover, in Mathlib.AlgebraicGeometry.Cover.Directed.
local instance coverOrd : Preorder (cover X).I₀ :=
  inferInstanceAs (Preorder (ccBasis X))

local instance coverDir : (cover X).LocallyDirected := by
  apply Scheme.Cover.LocallyDirected.ofIsBasisOpensRange (by simp only [range]; intros; rfl)
  simp only [range]
  change Opens.IsBasis (Set.range (Subtype.val : ccBasis X → X.Opens))
  rw [Subtype.range_val]
  exact basis X

end Basis

attribute [local instance] coverOrd coverDir

variable [IsLocallyNoetherian X]

omit [IsLocallyNoetherian X] in
lemma spec_cc [IsAffine X] [ConnectedSpace X] :
    ConnectedSpace (PrimeSpectrum Γ(X, ⊤)) :=
  X.isoSpec.hom.surjective.connectedSpace X.isoSpec.hom.continuous

public lemma chart_lisse (V : X.EtChart) [IsFinite V.hom] :
    ((EtSite X).chart V).Lisse := by
  have h (x : X.GeomPt) : Finite (x.Lift V.hom) ∧
      ∃ (U : X.EtChart) (_ : x.Lift U.hom),
        Nonempty (((EtSite X).chart V).Frame U (x.Lift V.hom)) := by
    obtain ⟨j, y, r⟩ := (cover X).exists_eq x.center
    let D := (cover X).X j
    obtain ⟨(ha : IsAffine D), hc⟩ := cover_prop X j
    let i : Sp Γ(D, ⊤) ⟶ X := D.isoSpec.inv ≫ (cover X).f j
    have v : x.center ∈ Set.range i := by
      obtain ⟨z, hz⟩ := D.isoSpec.inv.surjective y
      exact ⟨z, by rw [Scheme.Hom.comp_apply, hz, r]⟩
    have := spec_cc (X := D)
    have := OAI.AlgebraicGeometry.LisseRepresentation.isFinite_pull i V
    exact finite_and_nonempty_frame_of_pull (a := (EtSite X).chart V) i ((x.nonempty_lift_iff i).mpr v).some
      ((OAI.AlgebraicGeometry.LisseRepresentation.isLisse_finiteEtale_affine (V.pull i)).of_map (fun y => Lift.equiv y (V.isPullback i))
        (OverSite.squarePiece _ (V.isPullback i).toCommSq).map)
  exact ⟨.of_frames (fun x => by
    obtain ⟨U, v, s⟩ := (h x).2
    exact ⟨U, v, _, s⟩), fun x => (h x).1⟩

section

variable {M : (EtSite X).pt → Type*} {a : Sheets M}

omit [IsLocallyNoetherian X] in
lemma spec (ha : a.Lisse)
    {R : Type} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]
    (i : Sp R ⟶ X) [IsOpenImmersion i] :
    Nonempty (OAI.AlgebraicGeometry.LisseRepresentation.LocalFiniteEtaleModel a i) := by
  obtain ⟨B, _, _, _, _, e, he⟩ := (ha.pull (map i)).represent
  have : IsFinite (affine R B).hom := isFinite_specMap_iff_moduleFinite.mpr inferInstance
  refine OAI.AlgebraicGeometry.LisseRepresentation.LocalFiniteEtaleModel.of_section i (affine R B)
    (Sheets.mkSec _ (fun y u => (e y).symm (y.liftSol u)) ?_)
    (fun y => (e y).symm.bijective.comp y.liftSol.bijective)
  exact he.reflect (fun y => (e y).injective) ((Sheets.map_reindex ..).good.congr
    (fun y _ => ((e y).apply_symm_apply _).symm))

omit [IsLocallyNoetherian X] in
lemma affine_open {Y : Scheme.{0}} [ConnectedSpace Y] (ha : a.Lisse)
    (i : Y ⟶ X) [IsAffine Y] [IsOpenImmersion i] :
    Nonempty (OAI.AlgebraicGeometry.LisseRepresentation.LocalFiniteEtaleModel a i) := by
  let e : Sp Γ(Y, ⊤) ≅ Y := Y.isoSpec.symm
  have := spec_cc (X := Y)
  obtain ⟨p⟩ := spec ha (e.hom ≫ i)
  have := p.etale
  have := p.finite
  exact ⟨⟨p.C, p.π ≫ e.hom, by rw [Category.assoc, p.w],
    inferInstance, inferInstance, p.s,
    fun x v => p.bij x ⟨v.hom ≫ e.inv, by simp⟩⟩⟩

/-- Every finite locally constant sheaf is represented by a finite étale cover. -/
public theorem represent (ha : a.Lisse) :
    ∃ (U : X.EtChart) (_ : IsFinite U.hom)
      (e : ∀ x : X.GeomPt, x.Lift U.hom ≃ M x),
      a.Good (U := U) (fun x => e x) := by
  obtain ⟨h⟩ := nonempty_gluedFiniteEtaleModel (u := cover X) (a := a) (fun i => by
    obtain ⟨_, _⟩ := cover_prop X i
    exact (affine_open ha _).some)
  exact ⟨_, h.fin, h.exists_fiberRepresentation⟩

end

variable {Y : Scheme.{0}}
    {x y z : X.GeomPt} {a b : Y.GeomPt}
    {U V : X.EtChart}

@[expose] public section

/-- Transport on a finite étale cover. -/
def tr (U : X.EtChart) [IsFinite U.hom] (p : EtPath x y) :
    x.Lift U.hom ≃ y.Lift U.hom :=
  p.tr (chart_lisse U)

variable (U) [IsFinite U.hom]

lemma finite_lift (x : X.GeomPt) : Finite (x.Lift U.hom) :=
  (chart_lisse U).finite x

lemma tr_refl : tr U (.refl x) = .refl _ :=
  FPath.tr_refl ..

lemma tr_trans (p : EtPath x y) (q : EtPath y z) :
    tr U (p.trans q) = (tr U p).trans (tr U q) :=
  p.tr_trans q _

lemma tr_symm (p : EtPath x y) : tr U p.symm = (tr U p).symm :=
  p.tr_symm _

lemma tr_locallyConstant :
    IsLocallyConstant (tr (x := x) (y := y) U) :=
  FPath.locallyConstant_tr _

variable {U}

lemma natural [IsFinite V.hom] (f : U ⟶ V) (p : EtPath x y) (u : x.Lift U.hom) :
    tr V p (u.res f) = (tr U p u).res f :=
  p.tr_hom _ _ ((EtSite X).yonMap f) u

/-- Transport on any represented lisse system is given by transport on the cover.
Building on `represent` this applies to every such system. -/
lemma tr_good {M : (EtSite X).pt → Type*} {c : Sheets M} (hc : c.Lisse)
    {e : ∀ x : X.GeomPt, x.Lift U.hom → M x} (he : c.Good (U := U) e)
    (p : EtPath x y) (u : x.Lift U.hom) :
    p.tr hc (e x u) = e y (tr U p u) :=
  p.tr_map _ _ he.map u

omit [IsLocallyNoetherian X] in
lemma tr_send [IrreducibleSpace X]
    [IsLocallyNoetherian Y] {f : Y ⟶ X} {V : Y.EtChart} [IsFinite V.hom]
    {i : V.left ⟶ U.left} (h : CommSq i V.hom U.hom f)
    (p : EtPath a b) (v : a.Lift V.hom) :
    OAI.AlgebraicGeometry.EtalePath.transport U ((map f).sendPath p) (v.map h) = (tr V p v).map h := by
  rw [OAI.AlgebraicGeometry.EtalePath.transport, Geom.sendPath_tr]
  exact p.tr_map _ _ (OverSite.squarePiece _ h).map v

end

public lemma nhds_basis (p : EtPath x y) (N : Set (EtPath x y)) (hN : N ∈ nhds p) :
    ∃ (U : X.EtChart) (_ : IsFinite U.hom) (u : x.Lift U.hom),
      ∀ q, tr U q u = tr U p u → q ∈ N := by
  obtain ⟨c, v, hv⟩ := p.nhds_basis hN
  obtain ⟨U, _, e, he⟩ := represent c.lisse
  obtain ⟨u, rfl⟩ := (e x).surjective v
  exact ⟨U, inferInstance, u, fun q h => hv q (by rw [tr_good _ he, tr_good _ he, h])⟩

public lemma ext_path {p q : EtPath x y}
    (e : ∀ (U : X.EtChart) [IsFinite U.hom], tr U p = tr U q) :
    p = q := by
  by_contra h
  obtain ⟨U, _, u, w⟩ := nhds_basis q ({p}ᶜ) (isOpen_compl_singleton.mem_nhds (Ne.symm h))
  exact (w p (by rw [e U])) rfl

/-! ### Paths as natural isomorphisms -/

section

attribute [local instance] OAI.AlgebraicGeometry.EtalePath.FiberTransport.FiniteEtaleTestModel.fin

variable (g : OAI.AlgebraicGeometry.EtalePath.FiberTransport x y)

lemma exists_display (c : (EtSite X).FTest) : Nonempty (OAI.AlgebraicGeometry.EtalePath.FiberTransport.FiniteEtaleTestModel c) := by
  obtain ⟨U, _, e, he⟩ := represent c.lisse
  exact ⟨⟨U, e, he⟩⟩

def path : EtPath x y where
  test c := g.equivOnTest (exists_display c).some
  natural := g.equivOnTest_hom _ _

lemma follows (U : X.EtChart) [IsFinite U.hom] :
    tr U (path g) = g.t U := by
  ext u : 1
  let m := (chart_lisse U).model
  apply (m.equiv y).injective
  rw [← tr_good m.test.lisse m.to_map.good, FPath.tr_test]
  exact g.equivOnTest_good _ m.to_map.good u

end

public theorem paths (x y : X.GeomPt)
    (t : ∀ U : X.EtChart, [IsFinite U.hom] → x.Lift U.hom ≃ y.Lift U.hom)
    (nat : ∀ {U V : X.EtChart} [IsFinite U.hom] [IsFinite V.hom]
      (f : U ⟶ V) (u : x.Lift U.hom), t V (u.res f) = (t U u).res f) :
    ∃! p : EtPath x y, ∀ (U : X.EtChart) [IsFinite U.hom], tr U p = t U :=
  let g : OAI.AlgebraicGeometry.EtalePath.FiberTransport x y := ⟨t, nat⟩
  ⟨path g, follows g, fun _ h => ext_path fun U _ => (h U).trans (follows g U).symm⟩

open TopologicalSpace

public lemma local_conn : LocallyConnectedSpace X := by
  rw [locallyConnectedSpace_iff_subsets_isOpen_isConnected]
  intro x U hU
  obtain ⟨V, hv, xv, vw⟩ := Opens.isBasis_iff_nbhd.mp (basis X)
    (U := ⟨_, isOpen_interior⟩) (mem_interior_iff_mem_nhds.mpr hU)
  exact ⟨V, fun _ hy => interior_subset (vw hy), V.isOpen, xv,
    isConnected_iff_connectedSpace.mpr hv.2⟩

public lemma path_same (h : x.center ∈ connectedComponent y.center) :
    Nonempty (EtPath x y) := by
  have : LocallyConnectedSpace X := local_conn
  let U : X.Opens := ⟨_, isOpen_connectedComponent (x := y.center)⟩
  have : ConnectedSpace (U : Scheme) :=
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  suffices ∀ (u v : X.GeomPt), u.Lift U.ι → v.Lift U.ι → Nonempty (EtPath u v) from
    this x y (((x.nonempty_lift_iff _).mpr (U.range_ι ▸ h)).some)
      (((y.nonempty_lift_iff _).mpr (U.range_ι ▸ mem_connectedComponent)).some)
  intro u v hu hv
  induction u, hu using Lift.induction with
  | taut u =>
  induction v, hv using Lift.induction with
  | taut v =>
  exact (FPath.nonempty (preconnected _) u v).map (map U.ι).sendPath

end OAI.NumberTheory.Transcendence.PeriodLemmas.SchemePaths
