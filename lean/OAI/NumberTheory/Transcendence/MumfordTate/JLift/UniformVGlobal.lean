module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.UniformVSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.UniformHSpec
import OAI.NumberTheory.Transcendence.MumfordTate.JLift.UniformVUnion
import OAI.NumberTheory.Transcendence.MumfordTate.JLift.UniformVFinite
import OAI.NumberTheory.Transcendence.Deep.Primitive.HCover
import OAI.NumberTheory.Transcendence.Deep.Primitive.RZDomain
import OAI.NumberTheory.Transcendence.Deep.Absolute.Center
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.Proj.Coprod
import OAI.NumberTheory.Transcendence.Geo.Point.Residue
import OAI.NumberTheory.Transcendence.Geo.Point.Density
import OAI.NumberTheory.Transcendence.Geo.Scheme.FP
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure


noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.V

namespace Global

variable {K Ω : Type} [Field K] [Field Ω] {O : ValuationSubring K}
  {X : Scheme.{0}}

/-! ### Finite presentation in presence of a dense horizontal point -/

-- from Deep.Primitive.ModelSpace
private lemma of_dense_specMap {A C : CommRingCat.{0}} (f : A ⟶ C)
    [IsSchemeTheoreticallyDominant (Spec.map f)] : Function.Injective f := by
  have h : Function.Injective (Spec.map f).appTop := (Spec.map f).app_injective ⊤
  intro x y e
  obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).hom).2 x
  obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).hom).2 y
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_naturality,
    CommRingCat.comp_apply, CommRingCat.comp_apply] at e
  rw [h ((ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso C).hom).1 e)]

lemma ft_pre {A B : Type} [CommRing A] [CommRing B] (f : Sp A ⟶ Sp B)
    [LocallyOfFiniteType f] : (Sp.pre f).FiniteType :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
    (show LocallyOfFiniteType (Sp.map (Sp.pre f)) by rw [Sp.map_pre]; infer_instance)

lemma dense_lfp_aff {A : Type} [CommRing A] (f : Sp A ⟶ Sp O)
    [LocallyOfFiniteType f] (x : (Sp A).pt Ω) [hd : IsSchemeTheoreticallyDominant x.hom]
    (hx : Function.Injective (f.pt x).toRingHom) :
    LocallyOfFinitePresentation f := by
  have : IsSchemeTheoreticallyDominant (Sp.map x.toRingHom) := by
    rwa [Scheme.pt.toRingHom, Sp.map_pre]
  have inj : Function.Injective x.toRingHom := @of_dense_specMap _ _ _ this
  rw [← Sp.map_pre f] at hx ⊢
  rw [Sp.map_pt, Sp.toRingHom_pt] at hx
  refine (LocallyOfFinitePresentation.SpecMap_iff _).mpr
    (finitePresentation (Sp.pre f) (ft_pre f) (fun r hr a h => ?_))
  refine inj ?_
  rw [map_zero]
  apply (mul_eq_zero.mp (show x.toRingHom (Sp.pre f r) * x.toRingHom a = 0 from
    by rw [← map_mul, h, map_zero])).resolve_left
  exact (map_ne_zero_iff _ hx).mpr hr

lemma dense_lfp (f : X ⟶ Sp O) [LocallyOfFiniteType f]
    (x : X.pt Ω) [IsSchemeTheoreticallyDominant x.hom] [QuasiCompact x.hom]
    (hx : Function.Injective (f.pt x).toRingHom) :
    LocallyOfFinitePresentation f := by
  let : IsZariskiLocalAtSource (@LocallyOfFinitePresentation.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := _) (Q := RingHom.FinitePresentation)
  refine IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFinitePresentation)
    X.affineCover fun i => ?_
  rcases isEmpty_or_nonempty (X.affineCover.X i) with hem | hne
  · have : IsOpenImmersion (X.affineCover.f i ≫ f) := by infer_instance
    infer_instance
  let j := X.affineCover.f i
  obtain ⟨a, ha⟩ := x.hom.denseRange.exists_mem_open
    j.isOpenEmbedding.isOpen_range (Set.range_nonempty _)
  have hs : x.hom a = x.support := congrArg x.hom (Subsingleton.elim _ _)
  obtain ⟨y, e⟩ := (Scheme.pt.mem_range_pt_iff j x).mpr (hs ▸ ha)
  have pb : IsPullback (𝟙 _) y.hom x.hom j :=
    .of_horiz_isIso_mono ⟨(Category.id_comp _).trans (congrArg Scheme.pt.hom e.symm)⟩
  have dy : IsSchemeTheoreticallyDominant y.hom :=
    IsSchemeTheoreticallyDominant.of_isPullback pb
  refine @dense_lfp_aff _ _ _ _ _ _ _ _ (inferInstanceAs (LocallyOfFiniteType (j ≫ f))) y dy ?_
  change Function.Injective ((j ≫ f).pt y).toRingHom
  rwa [Scheme.pt.pt_comp, e]

/-! ### Charts on the RZ space -/

section

variable [CharZero K] [IsAlgClosed K] [IsAlgClosed Ω] [H.CoordTheorem]
  (a : K →+* Ω) (v : RZ Ω)

lemma chart_sp {B : Type} [CommRing B] (π : Sp B ⟶ Sp O) [LocallyOfFiniteType π]
    (x : (Sp B).pt Ω) (e : (π.pt x).toRingHom = a.comp O.subtype)
    (d : v ∈ RZ.dom x) :
    ∃ (Z : Scheme) (f : Z ⟶ Sp B) (z : Z.pt Ω),
      Nice (f ≫ π) ∧ f.pt z = x ∧ v ∈ RZ.dom z := by
  let := (Sp.pre π).toAlgebra
  have hft : Algebra.FiniteType O B := ft_pre π
  obtain ⟨s, hs⟩ := hft.out
  rw [← Sp.map_pre π, Sp.map_pt, Sp.toRingHom_pt] at e
  have ev (r : O) : x.toRingHom (Sp.pre π r) = a r := DFunLike.congr_fun e _
  rw [RZ.dom_sp] at d
  have := charZero_of_injective_ringHom a.injective
  obtain ⟨A, ⟨f, ef, hf⟩, av, sv⟩ := union_theorem O a v.ring
    (fun r => d ⟨_, ev r⟩) ((Set.image_subset_range x.toRingHom _).trans d)
    (s.finite_toSet.image _)
  have eq (r : O) : (f r : Ω) = x.toRingHom (Sp.pre π r) :=
    (DFunLike.congr_fun ef r).trans (ev r).symm
  have mem (b : B) : x.toRingHom b ∈ A := by
    have hb : b ∈ Algebra.adjoin O (s : Set B) := by rw [hs]; trivial
    induction hb using Algebra.adjoin_induction with
    | mem _ h => exact sv ⟨_, h, rfl⟩
    | algebraMap r => exact eq r ▸ (f r).2
    | add _ _ _ _ h k => rw [map_add]; exact add_mem h k
    | mul _ _ _ _ h k => rw [map_mul]; exact mul_mem h k
  let g := x.toRingHom.codRestrict A mem
  have ef' : f = g.comp (Sp.pre π) :=
    RingHom.ext (fun r => Subtype.ext (eq r))
  refine ⟨_, Sp.map g, Sp.pt A.subtype, ?_, ?_, ?_⟩
  · rwa [ef', Sp.map_comp, Sp.map_pre] at hf
  · rw [Sp.map_pt, Sp.toRingHom_pt]
    exact Sp.pt_toRingHom x
  · rw [RZ.dom_sp, Sp.toRingHom_pt]
    rintro _ ⟨y, rfl⟩
    exact av y.2

variable [IsAffine X] (π : X ⟶ Sp O) [LocallyOfFiniteType π]
  (x : X.pt Ω) (e : (π.pt x).toRingHom = a.comp O.subtype)

include e

lemma chart (d : v ∈ RZ.dom x) :
    ∃ (Z : Scheme) (f : Z ⟶ X) (z : Z.pt Ω),
      Nice (f ≫ π) ∧ f.pt z = x ∧ v ∈ RZ.dom z := by
  let i : X ≅ Sp Γ(X, ⊤) := X.isoSpec
  have e' : ((i.inv ≫ π).pt (i.hom.pt x)).toRingHom = a.comp O.subtype := by
    rwa [← Scheme.pt.pt_comp, Iso.hom_inv_id_assoc]
  obtain ⟨Z, f, z, h, hz, vz⟩ := chart_sp a v _ _ e' (RZ.dom_pt_subset _ _ d)
  exact ⟨Z, f ≫ i.inv, z, by rwa [Category.assoc],
    by rw [Scheme.pt.pt_comp, hz, ← Scheme.pt.pt_comp, i.hom_inv_id, Scheme.pt.pt_id], vz⟩

end

/-! ### Globalization at a geometric point -/

variable (π : X ⟶ Sp O) {Y Y' : Scheme}

/-- Weaker form of ViaNice at one point. -/
def Via (p : Y ⟶ X) (y : Y) : Prop :=
  ∃ (U : Scheme) (j : U ⟶ Y), IsOpenImmersion j ∧ y ∈ Set.range j ∧
    ∃ (Z : Scheme) (g : U ⟶ Z) (q : Z ⟶ X), g ≫ q = j ≫ p ∧ Nice (q ≫ π)

lemma via_comp (f : Y' ⟶ Y) (p : Y ⟶ X) (y : Y') (h : Via π p (f y)) :
    Via π (f ≫ p) y := by
  obtain ⟨U, j, hj, hy, Z, g, q, e, hn⟩ := h
  refine ⟨_, pullback.fst f j, inferInstance, ?_, Z, pullback.snd f j ≫ g, q, ?_, hn⟩
  · rw [Scheme.Pullback.range_fst]; exact hy
  · rw [Category.assoc, e, pullback.condition_assoc]

/-- A model is good for a valuation if every center admits the desired chart. -/
def AtCenters (p : Y ⟶ X) (y : Y.pt Ω) (v : RZ Ω) : Prop :=
  ∀ b : Y.pt v.ring, b.map v.ring.subtype = y → Via π p b.support

lemma centers_comp (f : Y' ⟶ Y) (p : Y ⟶ X) (y : Y'.pt Ω) (v : RZ Ω)
    (h : AtCenters π p (f.pt y) v) :
    AtCenters π (f ≫ p) y v := by
  intro b e
  apply via_comp
  rw [← Scheme.pt.support_pt]
  exact h _ (by rw [← Scheme.pt.pt_map, e])

/-- There is a projective model good for a set of valuations. -/
def GoodOn (x : X.pt Ω) (s : Set (RZ Ω)) : Prop :=
  ∃ (Y : Scheme) (p : Y ⟶ X) (y : Y.pt Ω),
    IsProjective p ∧ p.pt y = x ∧ ∀ v ∈ s, AtCenters π p y v

lemma good_union (x : X.pt Ω) {s t} (hs : GoodOn π x s) (ht : GoodOn π x t) :
    GoodOn π x (s ∪ t) := by
  obtain ⟨Y, p, y, hp, e, h⟩ := hs
  obtain ⟨Y', p', y', hp', e', h'⟩ := ht
  let z : (pullback p p').pt Ω :=
    ⟨pullback.lift y.hom y'.hom (congrArg Scheme.pt.hom (e.trans e'.symm))⟩
  have e₁ : (pullback.fst p p').pt z = y := Scheme.pt.ext (pullback.lift_fst ..)
  have e₂ : (pullback.snd p p').pt z = y' := Scheme.pt.ext (pullback.lift_snd ..)
  refine ⟨_, pullback.fst p p' ≫ p, z, inferInstance,
    by rw [Scheme.pt.pt_comp, e₁, e], ?_⟩
  rintro v (hv | hv)
  · exact centers_comp _ _ _ _ _ (by rw [e₁]; exact h v hv)
  · rw [pullback.condition]
    exact centers_comp _ _ _ _ _ (by rw [e₂]; exact h' v hv)

/-- The domain of a point of a nice chart suffices. -/
lemma good_chart [IsAffine X] (f : Y ⟶ X) (hn : Nice (f ≫ π)) (y : Y.pt Ω) :
    GoodOn π (f.pt y) (RZ.dom y) := by
  have := hn.affine
  have := hn.lfp
  have : IsQuasiProjective (f ≫ π) := .of_affine _
  have := IsQuasiProjective.of_comp f π
  obtain ⟨W, j, p, hj, hp, rfl⟩ := Deep.HCover.compactify f
  have := IsProjective.isProper p
  have : W.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from p]
    infer_instance
  refine ⟨W, p, j.pt y, hp, (Scheme.pt.pt_comp ..).symm, ?_⟩
  rintro v ⟨z, hz⟩ b hb
  have e : b = j.pt z :=
    RegularCenter.map_injective v.ring.subtype Subtype.val_injective (by
      beta_reduce
      rw [hb, ← Scheme.pt.pt_map, hz])
  exact ⟨Y, j, hj, ⟨z.support, by rw [e, Scheme.pt.support_pt]⟩,
    Y, 𝟙 Y, j ≫ p, Category.id_comp _, hn⟩

section

variable [IsAffine X] [LocallyOfFiniteType π] [CharZero K]
  [IsAlgClosed K] [IsAlgClosed Ω] [H.CoordTheorem] (a : K →+* Ω)
  (x : X.pt Ω) (e : (π.pt x).toRingHom = a.comp O.subtype)

include e

lemma good_dom : GoodOn π x (RZ.dom x) := by
  refine (RZ.isCompact_dom x).induction_on
    ⟨X, 𝟙 X, x, inferInstance, x.pt_id, fun _ h => h.elim⟩ ?_ (fun _ _ => good_union _ _) ?_
  · rintro s t h ⟨Y, p, y, hp, hy, g⟩
    exact ⟨Y, p, y, hp, hy, fun _ hv => g _ (h hv)⟩
  · intro v hv
    obtain ⟨Y, f, y, hn, hy, vd⟩ := chart a v π x e hv
    refine ⟨RZ.dom y, ?_, hy ▸ good_chart π f hn y⟩
    have := hn.lfp
    obtain ⟨U, ho, eq⟩ := RZ.dom_ft (f ≫ π) y
    rw [Scheme.pt.pt_comp, hy] at eq
    rw [eq] at vd ⊢
    exact Filter.inter_mem
      (Filter.mem_of_superset self_mem_nhdsWithin (RZ.dom_pt_subset π x))
      (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds vd.2))

/-- Close the point in the model produced by `good_dom`. This makes the map
LFP and ensures the center criterion suffices. -/
lemma at_point :
    ∃ (Y : Scheme) (p : Y ⟶ X),
      IsProjective p ∧ LocallyOfFinitePresentation p ∧
      x.support ∈ Set.range p ∧ (∀ y, Via π p y) := by
  obtain ⟨W, p, w, hp, hw, h⟩ := good_dom π a x e
  let j := w.hom.imageι
  let q := j ≫ p
  have := IsProjective.of_isClosedImmersion j
  have := IsProjective.isProper q
  let y : Scheme.pt _ Ω := ⟨w.hom.toImage⟩
  have hy : j.pt y = w := Scheme.pt.ext w.hom.toImage_imageι
  have hx : q.pt y = x := by rw [Scheme.pt.pt_comp, hy, hw]
  have : IsSchemeTheoreticallyDominant y.hom :=
    inferInstanceAs (IsSchemeTheoreticallyDominant w.hom.toImage)
  have : QuasiCompact y.hom := by infer_instance
  have := dense_lfp (q ≫ π) y (by
    rw [Scheme.pt.pt_comp, hx, e]
    exact a.injective.comp Subtype.val_injective)
  refine ⟨_, q, inferInstance, IsFP.lfp_of_comp q π,
    ⟨y.support, by rw [← Scheme.pt.support_pt, hx]⟩, ?_⟩
  intro t
  obtain ⟨v, b, hb, rfl⟩ := RZ.of_dominant y t
  have hv : v ∈ RZ.dom x := hx ▸ RZ.dom_pt_subset q y ⟨b, hb⟩
  exact centers_comp π j p y v (by rw [hy]; exact h v hv) b hb

end

/-! ### Coproduct and generic fiber -/

lemma viaNice (p : Y ⟶ X) (h : ∀ y, Via π p y) : ViaNice π p := by
  intro y
  obtain ⟨W, j, _, hy, Z, g, q, e, hn⟩ := h y
  obtain ⟨_, ⟨U, hu, rfl⟩, hy, le⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hy j.isOpenEmbedding.isOpen_range
  change Y.Opens at U
  refine ⟨U, hy, hu, Z, IsOpenImmersion.lift j U.ι (by rwa [U.range_ι]) ≫ g, q, ?_, hn⟩
  rw [Category.assoc, e, IsOpenImmersion.lift_fac_assoc]

def Model (s : Set X) (M : SFT X) : Prop :=
  IsProjective M.π ∧ LocallyOfFinitePresentation M.π ∧
  s ⊆ Set.range M.π ∧ (∀ y, Via π M.π y)

lemma coprod {I : Type} [Finite I] (x : I → X) (M : I → SFT X)
    (h : ∀ i, Model π {x i} (M i)) :
    Model π (Set.range x) (∐ M) := by
  let : IsZariskiLocalAtSource (@LocallyOfFinitePresentation.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := _) (Q := RingHom.FinitePresentation)
  refine ⟨(SFT.isProjective_sigma M).mpr (fun i => (h i).1),
    (SFT.sigma_local_iff (P := @LocallyOfFinitePresentation) M).mpr (fun i => (h i).2.1),
    ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨y, hy⟩ := (h i).2.2.1 (Set.mem_singleton _)
    exact ⟨(Sigma.ι M i).hom y, by rw [← Scheme.Hom.comp_apply, (Sigma.ι M i).over, hy]⟩
  · intro y
    obtain ⟨i, y, rfl⟩ := SFT.exists_sigmaι M y
    obtain ⟨U, j, _, ⟨z, rfl⟩, Z, g, q, e, hn⟩ := (h i).2.2.2 y
    exact ⟨U, j ≫ (Sigma.ι M i).hom, inferInstance, ⟨z, rfl⟩,
      Z, g, q, by rw [Category.assoc, (Sigma.ι M i).over, e], hn⟩

local notation "G" => (pullback π (Sp.map O.subtype) : Scheme)
local notation "g₁" => pullback.fst π (Sp.map O.subtype)
local notation "g₂" => pullback.snd π (Sp.map O.subtype)

lemma range_generic (x : X) (hx : (π x).asIdeal = ⊥) :
    x ∈ Set.range g₁ := by
  rw [Scheme.Pullback.range_fst, Set.mem_preimage]
  refine ⟨(⟨⊥, inferInstance⟩ : PrimeSpectrum K), PrimeSpectrum.ext ?_⟩
  rw [hx]
  exact (RingHom.injective_iff_ker_eq_bot O.subtype).mp Subtype.val_injective

variable [IsAffine X] [LocallyOfFiniteType π] [CharZero K] [IsAlgClosed K] [H.CoordTheorem]

lemma model_point (t : G) : ∃ M, Model π {g₁ t} M := by
  let z := ((G).ptRes t).map (algebraMap _ (AlgebraicClosure ((G).residueField t)))
  have hz : z.support = t := by rw [Scheme.pt.support_map, Scheme.pt.support_ptRes]
  obtain ⟨Y, p, hp, hf, ht, hv⟩ := at_point π ((g₂).pt z).toRingHom ((g₁).pt z) (by
    rw [← Scheme.pt.pt_comp, pullback.condition, Scheme.pt.pt_comp,
      Sp.map_pt, Sp.toRingHom_pt])
  rw [Scheme.pt.support_pt, hz] at ht
  have := IsProjective.isProper p
  have : IsSFT p := {}
  exact ⟨⟨Y, p⟩, hp, hf, Set.singleton_subset_iff.mpr ht, hv⟩

lemma model : ∃ M, Model π (Set.range g₁) M := by
  have : AlgebraicGeometry.IsNoetherian G := {}
  have : Finite (genericPoints G) :=
    genericPoints.finite TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  choose M h using (fun t : genericPoints G => model_point π t)
  obtain ⟨hp, hf, lifts, hv⟩ := coprod π _ M h
  refine ⟨∐ M, hp, hf, ?_, hv⟩
  have := IsProjective.isProper (∐ M).π
  rintro _ ⟨t, rfl⟩
  exact closure_minimal (s := genericPoints G) (fun t ht => lifts ⟨⟨t, ht⟩, rfl⟩)
    ((∐ M).π.isClosedMap.isClosed_range.preimage (g₁).continuous)
    (show t ∈ _ by rw [genericPoints.closure]; trivial)

end Global

public theorem LocalUniformization.assemblyStep [H.CoordTheorem] :
    LocalUniformization where
  uniformize π _ := by
    obtain ⟨M, hp, hf, lifts, hv⟩ := Global.model π
    exact ⟨M.X, M.π, IsProjective.isProper _, hf,
      fun x hx => lifts (Global.range_generic π x hx), Global.viaNice π M.π hv⟩

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.V
