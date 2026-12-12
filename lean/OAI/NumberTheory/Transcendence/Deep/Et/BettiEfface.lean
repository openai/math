module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.Effacement
public import OAI.NumberTheory.Transcendence.Deep.Artin.BET
public import OAI.NumberTheory.Transcendence.Deep.Et.LocalSpec

import OAI.NumberTheory.Transcendence.Geo.Topos.PushBCSingle
import OAI.NumberTheory.Transcendence.Geo.Topos.Pairing
import OAI.NumberTheory.Transcendence.Deep.Artin.EBOps
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import OAI.NumberTheory.Transcendence.Geo.Topos.OverSliceBC
import OAI.NumberTheory.Transcendence.Geo.An.Coprod
import OAI.NumberTheory.Transcendence.Geo.Betti.Coprod

/-!
# Local effacement, with arithmetic covers

Every positive-degree finite-coefficient Betti class on a separated
scheme finite type over ℚ (or any subfield of ℂ) dies on some surjective
étale morphism in this category.

Pass to étale cohomology over the algebraic closure by comparison.
Pushforward back along the projection is exact (integral morphism).
So the class, read via this pushforward, dies locally for the original
étale topology.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

attribute [local irreducible] Cx.Hom.H CxSh.god

private lemma localEff {S : Site} {T : Site}
    (f : Geom S T) (A : CxSh S) (q : T.pt) (n : ℤ)
    (hn : Subsingleton (((f.pushCx A).stalk q).H n))
    (x : A.globalCx.H n) :
    ∃ V, Nonempty (T.ptOver V q) ∧ (A.globalRes (f.overSh V)).H n x = 0 := by
  obtain ⟨U, ⟨t⟩⟩ := T.inhabited q
  obtain ⟨V, s, i, -, e⟩ :=
    (f.pushCxGerm_H_eq A t n ((A.globalRes _).H n x) 0).mp (Subsingleton.elim ..)
  rw [map_zero, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H] at e
  exact ⟨V, ⟨s⟩, e⟩

private lemma kill {S : Site} {T : Site}
    {A : CxSh S} {B : CxSh T} (u : A.Arrow B)
    {V : Sh S} (k : Sh.Piece u.base V (Sh.const T Unit))
    {n : ℤ} {x : A.Rsections.H n}
    (e : (A.god.globalRes V).H n x = 0) :
    u.rg.H n x = 0 := by
  have eq : u.rg = (u.god.onSection k).comp (A.god.globalRes V) := rfl
  rw [eq, Cx.Hom.comp_H, AddMonoidHom.comp_apply, e, map_zero]

universe u

/-- Integrated local effacement: the pullback target may map to any refinement. -/
public lemma Et.efface_integral [EtIntegralBC.{u}]
    {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIntegralHom f]
    (q : Y.GeomPt) {A : Type u} [AddCommGroup A] {n : ℤ}
    (hn : 0 < n) (x : cohom A X n) :
    ∃ V : Y.EtChart, Nonempty (q.Lift V.hom) ∧
      ∀ {Z} (j : Z ⟶ X) (g : Z ⟶ V.left), j ≫ f = g ≫ V.hom → (pull A j).H n x = 0 := by
  have van : Subsingleton ((((EtSite.map f).Rpush (coeff A X)).stalk q).H n) := by
    have le : (coeff A X).IsLE 0 := fun _ => Cx.single.isLE
    have := (le.pushCx (EtSite.map f)).H q n hn
    exact (EtIntegralBC.pushToR f ⟨_, coeff_isGE A X⟩ q n).surjective.subsingleton
  obtain ⟨V, t, e⟩ := localEff (EtSite.map f) (coeff A X).god q n van x
  refine ⟨V,t,fun j g w => ?_⟩
  exact kill (.const (EtSite.map j) (.id _)) (OverSite.pullPiece EtField.sp V ⟨w⟩) e

namespace Refine
open SFT Betti

set_option backward.isDefEq.respectTransparency.types false in
/-- Consolidate a family into a single étale cover. -/
private lemma together {S : Scheme.{0}} (s : S.pt ℂ)
    (X : SFT S) [CompactSpace X.X] (A : Type) [AddCommGroup A]
    (n : ℤ) (x : cohom A (X.pt s) n)
    (loc : ∀ p : X.X, ∃ (Y : SFT S) (f : Y ⟶ X),
      Etale f.hom ∧ p ∈ Set.range f.hom ∧ (pull A (f.an s)).H n x = 0) :
    ∃ (Y : SFT S) (f : Y ⟶ X),
      Etale f.hom ∧ Surjective f.hom ∧ (pull A (f.an s)).H n x = 0 := by
  choose Y f et hit kill using loc
  obtain ⟨I,-,cover⟩ := isCompact_univ.elim_nhds_subcover (fun p => Set.range (f p).hom)
    (fun p _ => (f p).hom.isOpenMap.isOpen_range.mem_nhds (hit p))
  let U (i : I) := Y i.val
  let g : ∐ U ⟶ X := Sigma.desc (fun i => f i.val)
  have w i : Sigma.ι U i ≫ g = f i.val := Sigma.ι_comp_desc _ _
  have w' i : (Sigma.ι U i).hom ≫ g.hom = (f i.val).hom := congrArg Hom.hom (w i)
  refine ⟨∐ U, g, ?_, ⟨fun p => ?_⟩, ?_⟩
  · apply (IsZariskiLocalAtSource.iff_of_openCover (P := @Etale) (sigmaCover U)).mpr
    intro i
    show Etale ((Sigma.ι U i).hom ≫ g.hom)
    rw [w']
    exact et _
  · obtain ⟨q,hq,y,hy⟩ := Set.mem_iUnion₂.mp (cover (Set.mem_univ p))
    exact ⟨(Sigma.ι U ⟨q,hq⟩).hom y, by rw [← Scheme.Hom.comp_apply, w']; exact hy⟩
  · apply (bijective_pull_H_of_sigma A (fun i => (Sigma.ι U i).an s)
      (sigmaPtHomeo U s).isHomeomorph n).injective
    funext i
    dsimp only
    rw [map_zero, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← pull_comp, ← comp_an,
      w, kill]

private lemma viaIntegral
    [EtIntegralBC.{0}] [ZigComparison] [ArtinComparison]
    {S : Scheme.{0}} [IsAffine S]
    {k : Type} [Field k] [IsAlgClosed k]
    (u : Sp k ⟶ S) [IsIntegralHom u] (s : (Sp k).pt ℂ)
    (X : SFT S) (m : ℕ) [NeZero m] (n : ℤ) (hn : 0 < n) :
    LocallyEffaceable (u.pt s) (ZMod m) n X := by
  let c (W : SFT S) : C((W.baseChange u).pt s, W.pt (u.pt s)) :=
    ⟨_, ((W.cart u).ptHomeo rfl).continuous⟩
  intro x
  have := QuasiCompact.compactSpace_of_compactSpace X.π
  refine together _ X _ n x ?_
  obtain ⟨z, ez⟩ := (Arch.bijective_EB (X.baseChange u) s m n).surjective
    ((pull (ZMod m) (c X)).H n x)
  intro p
  obtain ⟨q, rfl⟩ := OverPoint.center_surjective p
  have : IsIntegralHom (X.cart u).hom :=
    MorphismProperty.of_isPullback (P := @IsIntegralHom) (X.cart u).pb.flip inferInstance
  obtain ⟨V,v,h⟩ := Et.efface_integral (X.cart u).hom q hn z
  obtain ⟨a, ha⟩ := (q.nonempty_lift_iff V.hom).mp v
  obtain ⟨U,hU,mem,-⟩ :=
    exists_isAffineOpen_mem_and_subset (show a ∈ (⊤ : V.left.Opens) from trivial)
  have : IsAffine U := hU
  have : IsSFT ((U.ι ≫ V.hom) ≫ X.π) := ⟨⟩
  let Y : SFT S := ⟨_, (U.ι ≫ V.hom) ≫ X.π⟩
  let f : Y ⟶ X := ⟨U.ι ≫ V.hom,rfl⟩
  refine ⟨Y,f,inferInstanceAs (Etale (U.ι ≫ V.hom)),⟨⟨a,mem⟩, ha⟩, ?_⟩
  apply (pull_qiso_of_homeo (A := ZMod m) (c Y) ((Y.cart u).ptHomeo rfl).isHomeomorph n).injective
  have nat : (c X).comp ((f.baseChange u).an s) = (f.an (u.pt s)).comp (c Y) :=
    ContinuousMap.ext (baseChange_pt f u)
  erw [map_zero, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← pull_comp, ← nat,
    pull_comp, Cx.Hom.comp_H, AddMonoidHom.comp_apply, ← ez, ← Arch.EB_pull,
    h _ ((Y.cart u).hom ≫ U.ι) (by rw [baseChange_cart, Category.assoc]), map_zero]

public theorem locallyEffaceable_zmod
    [EtIntegralBC.{0}] [ZigComparison] [ArtinComparison]
    {K : Type} [Field K] (s : (Sp K).pt ℂ)
    (X : SchFT K) (m : ℕ) [NeZero m] (n : ℤ) (hn : 0 < n) :
    LocallyEffaceable s (ZMod m) n X := by
  let := s.toRingHom.toAlgebra
  let σ : AlgebraicClosure K →ₐ[K] ℂ := IsAlgClosed.lift
  let u := Sp.map (algebraMap K (AlgebraicClosure K))
  have : IsIntegralHom u := IsIntegralHom.SpecMap_iff.mpr
    (Algebra.IsIntegral.isIntegral (R := K))
  have e : u.pt (Sp.pt σ.toRingHom) = s := by
    rw [Sp.map_pt]
    simpa using (show Sp.pt (algebraMap K ℂ) = s from Sp.ptEquiv.symm_apply_apply s)
  rw [← e]
  exact viaIntegral u _ X m n hn

public theorem LocalBettiEffaceable.assemblyStep
    [EtIntegralBC.{0}] [ZigComparison] [ArtinComparison] :
    LocalBettiEffaceable where
  eff n hn X := locallyEffaceable_zmod _ X _ n hn

end Refine
end OAI.NumberTheory.Transcendence
