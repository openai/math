module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.SegreLocus
public import OAI.NumberTheory.Transcendence.Geo.An.Set
public import OAI.NumberTheory.Transcendence.IteratedPeriods.AffineCharts.Coordinates
public import OAI.NumberTheory.Transcendence.IteratedPeriods.AlgebraicLocus.SmoothLoops

/-!
# Smooth opens of the support closure

The complex points of a smooth neighborhood in the reduced support closure
give a smooth open in affine coordinates. The monodromy image on this open
is independent of the neighborhood.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.AffineCharts

open AlgebraicLocus CategoryTheory AlgebraicGeometry Set Topology

variable {P : CF} {X : SchFT P} {x : Points X}

def op (X : SchFT P) (S : Set (Points X)) : Prop :=
  ∃ t : Set X.X, IsOpen t ∧ supp ⁻¹' t = S

/-- Closure of the support. -/
def supportClosure (x : Points X) : SFT.Locus X :=
  .closed X ⟨closure {supp x}, isClosed_closure⟩

lemma supp_mem_supportClosure : supp x ∈ supportClosure x := subset_closure (mem_singleton _)

abbrev closureScheme (x : Points X) := (supportClosure x).sub

instance isClosedImmersion_supportClosure : IsClosedImmersion (supportClosure x).imm.hom :=
  SFT.Locus.isClosed_imm _

abbrev pin (P : CF) : (Sp P).pt ℂ := Sp.pt (algebraMap P ℂ)

lemma locus_eq :
    locusOfOpens (op X) x = supp ⁻¹' (supportClosure x : Set X.X) := by
  ext y
  change _ ↔ supp y ∈ closure {supp x}
  rw [mem_closure_iff]
  constructor
  · intro h t o hy
    exact ⟨_, h _ ⟨_, o, rfl⟩ hy, rfl⟩
  · rintro h _ ⟨t, o, rfl⟩ hy
    change supp x ∈ t
    exact inter_singleton_nonempty.mp (h _ o hy)

lemma range_closureScheme :
    range ((supportClosure x).imm.an (pin P)) = locusOfOpens (op X) x :=
  ((supportClosure x).imm.range_an_eq _ (supportClosure x).range_imm).trans locus_eq.symm

open MvPolynomial

variable {V : Chart X}

abbrev Presentation.piece (G : Presentation V) : AffineLocusChart P (op X) where
  I := G.J
  dom := G.dom
  eval := G.eval
  closed := ⟨{p | aeval G.a p = 0}, Set.ext (fun _ => G.equations)⟩
  emb := G.emb
  send p := ⟨G.basic p, G.isOpen_basic p, G.pre_basic p⟩
  pull := by
    rintro _ ⟨t, o, rfl⟩ y hy
    have : supp (G.eval y) ∈ range V.i :=
      V.mem_range.mp (G.range_eval.subset (mem_range_self y))
    obtain ⟨p, hp, h⟩ := G.refine_basic this o hy
    exact ⟨p, (G.mem_basic p y).mp hp, fun w hw => h ((G.mem_basic p w).mpr hw)⟩

lemma Presentation.pullback_supportClosure (G : Presentation V) (y : G.dom) :
    G.piece.pullback (supp ⁻¹' (supportClosure (G.eval y) : Set X.X)) = algLocus P y.val :=
  locus_eq ▸ G.piece.pullback_locusOfOpens y

def pieces (X : SchFT P) : Set (AffineLocusChart P (op X)) :=
  {p | ∃ (V : Chart X) (G : Presentation V), G.piece = p}

lemma covered (x : Points X) : ∃ D ∈ pieces X, x ∈ range D.eval := by
  obtain ⟨V, h⟩ := eval_exists x
  obtain ⟨G⟩ := V.exists_presentation
  exact ⟨G.piece, ⟨V, G, rfl⟩, G.range_eval.symm.subset h⟩

/-- Opens in the reduced closed subscheme. -/
abbrev LocusOpens (x : Points X) := (closureScheme x).X.Opens

abbrev openSubscheme (U : LocusOpens x) := (closureScheme x).openSub U

def openMap (U : LocusOpens x) : openSubscheme U ⟶ X :=
  (closureScheme x).openImm U ≫ (supportClosure x).imm

instance isImmersion_openMap (U : LocusOpens x) : IsImmersion (openMap U).hom := by
  unfold openMap
  rw [SFT.comp_hom]
  infer_instance

def openPoints (U : LocusOpens x) : Set (Points X) :=
  supp ⁻¹' ((supportClosure x).imm.hom '' (U : Set (closureScheme x).X))

lemma openPoints_mono : Monotone (openPoints (x := x)) :=
  fun _ _ h => preimage_mono (image_mono h)

lemma openPoints_subset_locus (U : LocusOpens x) : openPoints U ⊆ locusOfOpens (op X) x := by
  rw [locus_eq, ← (supportClosure x).range_imm]
  exact preimage_mono (image_subset_range _ _)

lemma range_openMap (U : LocusOpens x) :
    range ((openMap U).an (pin P)) = openPoints U := by
  have h : range (openMap U).hom = (supportClosure x).imm.hom '' (U : Set (closureScheme x).X) := by
    rw [openMap, SFT.comp_hom, Scheme.Hom.comp_base, TopCat.coe_comp, range_comp,
      SFT.openImm_hom, U.range_ι]
  exact (openMap U).range_an_eq _ h

lemma isEmbedding_openMap (U : LocusOpens x) : IsEmbedding ((openMap U).an (pin P)) :=
  (openMap U).isEmbedding_an _

/-- Smoothness of the open subscheme over the base field. -/
def IsSmooth (U : LocusOpens x) : Prop := Smooth (openSubscheme U).π

def main (x : Points X) : LocusOpens x := (closureScheme x).π.smoothLocus

private lemma smooth_iff_range_subset {Z : Scheme.{0}} (i : Z ⟶ (closureScheme x).X) [IsOpenImmersion i] :
    Smooth (i ≫ (closureScheme x).π) ↔ range i ⊆ (main x : Set (closureScheme x).X) := by
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq,
    ← TopologicalSpace.Opens.coe_eq_univ]
  change i ⁻¹' (main x : Set (closureScheme x).X) = univ ↔ _
  exact preimage_eq_univ_iff

lemma isSmooth_iff {U : LocusOpens x} : IsSmooth U ↔ U ≤ main x := by
  refine (smooth_iff_range_subset U.ι).trans ?_
  rw [U.range_ι]; rfl

/-- A smooth open containing the given point. -/
structure SmoothNeighborhood (x : Points X) where
  u : LocusOpens x
  smooth : IsSmooth u
  mem : x ∈ openPoints u

namespace Presentation

variable (G : Presentation V)

/-- A basic-open piece of the locus. -/
def basicLocusOpen (x : Points X) (p : MvPolynomial G.J P) : LocusOpens x :=
  (supportClosure x).imm.hom ⁻¹ᵁ ⟨G.basic p, G.isOpen_basic p⟩

lemma openPoints_basic (p) :
    openPoints (G.basicLocusOpen x p) = locusOfOpens (op X) x ∩ supp ⁻¹' G.basic p := by
  rw [locus_eq, ← (supportClosure x).range_imm, ← preimage_inter, inter_comm,
    ← image_preimage_eq_inter_range]
  rfl

section Model

variable (t : V.Soln)

def quotientAt : V.A →ₐ[P] coordinateRing P (G.read t) :=
  (Sol.equivAlgHom t).codRestrict _ (by
    intro a
    obtain ⟨p, rfl⟩ := G.gen a
    rw [← AlgHom.comp_apply, comp_aeval]
    change aeval (G.read t) p ∈ _
    rw [← evaluatePolynomial_val P]
    exact Subtype.property _)

lemma q_aeval (p) :
    G.quotientAt t (aeval G.a p) = evaluatePolynomial P (G.read t) p :=
  Subtype.ext ((DFunLike.congr_fun (comp_aeval _ (Sol.equivAlgHom t)) p).trans
    (evaluatePolynomial_val P _ _).symm)

lemma q_surj : Function.Surjective (G.quotientAt t) := by
  intro a
  obtain ⟨p, rfl⟩ := evaluatePolynomial_surjective _ _ a
  exact ⟨_, G.q_aeval t p⟩

lemma range_q :
    range (Sp.map (G.quotientAt t).toRingHom) =
      V.i ⁻¹' (supportClosure (V.eval t) : Set X.X) := by
  change _ = V.i ⁻¹' closure {supp (V.eval t)}
  rw [supp, V.eval_val, Scheme.pt.support_pt,
    V.i.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage V.i.continuous,
    ← image_singleton, preimage_image_eq _ V.i.isOpenEmbedding.injective]
  refine Eq.trans ?_ (PrimeSpectrum.closure_singleton _).symm
  refine (range_comap_of_surjective _ (G.quotientAt t).toRingHom (G.q_surj t)).trans (congrArg _ ?_)
  ext a
  have h := Sp.complex_support_mem t.pt a
  rw [Sol.toRingHom_pt] at h
  replace h := (PrimeSpectrum.mem_basicOpen _ _).symm.trans h
  change G.quotientAt t a = 0 ↔ _
  rw [Subtype.ext_iff]
  exact (not_iff_not.mp h).symm

lemma model :
    ∃ i : Sp (coordinateRing P (G.read t)) ⟶ (closureScheme (V.eval t)).X, IsOpenImmersion i ∧
      i ≫ (supportClosure (V.eval t)).imm.hom = Sp.map (G.quotientAt t).toRingHom ≫ V.i ∧
      range i = (supportClosure (V.eval t)).imm.hom ⁻¹' range V.i := by
  let j := Sp.map (G.quotientAt t).toRingHom
  have : IsClosedImmersion j := IsClosedImmersion.spec_of_surjective _ (G.q_surj t)
  let L := supportClosure (V.eval t)
  have e : range (j ≫ V.i) = (L : Set X.X) ∩ range V.i := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, range_comp, G.range_q,
      image_preimage_eq_inter_range]
  obtain ⟨i, h⟩ := IsImmersion.exists_lift_reduced L.imm.hom (j ≫ V.i)
    (by rw [e, L.range_imm]; exact inter_subset_left)
  have r : range i = L.imm.hom ⁻¹' range V.i := by
    rw [← preimage_image_eq (range i) L.imm.hom.isEmbedding.injective,
      ← range_comp]
    change L.imm.hom ⁻¹' range (i ≫ L.imm.hom) = _
    rw [h, e, preimage_inter, ← L.range_imm, preimage_range, univ_inter]
  have : IsImmersion i := (IsImmersion.comp_iff _ L.imm.hom).mp (by rw [h]; infer_instance)
  refine ⟨i, IsImmersion.isOpen_of_open_range _ ?_, h, r⟩
  rw [r]
  exact V.i.isOpenEmbedding.isOpen_range.preimage L.imm.hom.continuous

variable (p : MvPolynomial G.J P)

lemma patch_model :
    ∃ i : Sp (LocalizedCoordinateRing P (G.read t) p) ⟶ (closureScheme (V.eval t)).X, IsOpenImmersion i ∧
      i ≫ (closureScheme (V.eval t)).π = Sp.map (algebraMap _ _) ∧
      range i = (G.basicLocusOpen (V.eval t) p : Set (closureScheme (V.eval t)).X) := by
  obtain ⟨i, io, h, r⟩ := G.model t
  let R := ↥(coordinateRing P (G.read t))
  let B := LocalizedCoordinateRing P (G.read t) p
  let b := evaluatePolynomial P (G.read t) p
  let j : Sp B ⟶ Sp R := Sp.map (algebraMap R B)
  have : IsOpenImmersion j := IsOpenImmersion.of_isLocalization b
  refine ⟨j ≫ i, inferInstance, ?_, ?_⟩
  · have e : i ≫ (closureScheme (V.eval t)).π = Sp.map (algebraMap P R) := by
      rw [← (supportClosure (V.eval t)).imm.over, ← Category.assoc, h, Category.assoc, V.over,
        ← Sp.map_comp]
      exact congrArg Sp.map (RingHom.ext fun a => (G.quotientAt t).commutes a)
    rw [Category.assoc, e]
    dsimp only [j]
    rw [← Sp.map_comp]
    exact congrArg Sp.map (IsScalarTower.algebraMap_eq P R B).symm
  · have pre : i ⁻¹' (G.basicLocusOpen (V.eval t) p : Set (closureScheme (V.eval t)).X) = range j := by
      change (i ≫ (supportClosure (V.eval t)).imm.hom) ⁻¹' G.basic p = _
      erw [h, Scheme.Hom.comp_base, TopCat.coe_comp, preimage_comp, basic,
        preimage_image_eq _ V.i.isOpenEmbedding.injective]
      refine Eq.trans ?_ (PrimeSpectrum.localization_away_comap_range B b).symm
      rw [show b = (G.quotientAt t).toRingHom (aeval G.a p) from (G.q_aeval t p).symm]
      rfl
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, range_comp, ← pre]
    exact image_preimage_eq_of_subset (by rw [r]; exact preimage_mono (image_subset_range _ _))

end Model

lemma isSmooth_basic (w : G.dom) (p) :
    IsSmooth (G.basicLocusOpen (G.eval w) p) ↔ Algebra.Smooth P (LocalizedCoordinateRing P w.val p) := by
  obtain ⟨t, rfl⟩ := G.span.surjective w
  rw [G.eval_span, isSmooth_iff]
  obtain ⟨i, _, e, r⟩ := G.patch_model t p
  have h := smooth_iff_range_subset i
  rw [e, r] at h
  refine h.symm.trans ?_
  exact HasRingHomProperty.Spec_iff.trans RingHom.smooth_algebraMap

lemma pullback_basic (w : G.dom) (p) :
    G.piece.pullback (openPoints (G.basicLocusOpen (G.eval w) p)) = principalOpen P w.val p := by
  rw [G.openPoints_basic]
  ext z
  change _ ↔ z ∈ algLocus P w.val ∧ _
  rw [← G.piece.pullback_locusOfOpens w]
  exact ⟨fun ⟨h, q, r⟩ => ⟨⟨h, q⟩, (G.mem_basic p ⟨_, h⟩).mp r⟩,
    fun ⟨⟨h, q⟩, r⟩ => ⟨h, q, (G.mem_basic p ⟨_, h⟩).mpr r⟩⟩

lemma smooth_part (w : G.dom) (D : SmoothNeighborhood (G.eval w)) :
    SmoothOpen P w.val (G.piece.pullback (openPoints D.u)) where
  mem := ⟨w.property, D.mem⟩
  cover := by
    rintro z ⟨hz, a, ha, e⟩
    have hr : supp (G.eval ⟨z, hz⟩) ∈ range V.i :=
      V.mem_range.mp (G.range_eval.subset (mem_range_self _))
    let j := (supportClosure (G.eval w)).imm.hom
    obtain ⟨A, o, r⟩ := j.isEmbedding.isInducing.isOpen_iff.mp D.u.isOpen
    obtain ⟨p, hp, s⟩ := G.refine_basic hr o (e ▸ (r.symm.subset ha))
    have sub : G.basicLocusOpen (G.eval w) p ≤ D.u :=
      (preimage_mono s).trans r.subset
    refine ⟨p, ?_, ?_, (G.isSmooth_basic _ _).mp
      (isSmooth_iff.mpr (sub.trans (isSmooth_iff.mp D.smooth)))⟩
    · rw [← G.pullback_basic]
      exact ⟨hz, a, show j a ∈ G.basic p from e.symm ▸ hp, e⟩
    · rw [← G.pullback_basic]
      exact fun y ⟨hy, yh⟩ => ⟨hy, openPoints_mono sub yh⟩

end Presentation

lemma SmoothNeighborhood.globalSmooth (D : SmoothNeighborhood x) :
    SmoothLocusOpen (pieces X) x (openPoints D.u) :=
  ⟨covered, D.mem, openPoints_subset_locus _, by rintro _ ⟨V, G, rfl⟩ w rfl; exact G.smooth_part w D⟩

private lemma local_window (w : Window (pieces X) x) (y : w.U) :
    ∃ U : LocusOpens x, IsSmooth U ∧ w.map y ∈ openPoints U ∧ openPoints U ⊆ range w.map := by
  obtain ⟨_, ⟨V, G, rfl⟩, t, rfl, B, s⟩ := w
  obtain ⟨p, h, k, f⟩ := s.cover y y.property
  refine ⟨G.basicLocusOpen (G.eval t) p, (G.isSmooth_basic _ _).mpr f,
    ((G.pullback_basic t p).symm.subset h).choose_spec, ?_⟩
  intro z hz
  have hh := hz
  rw [G.openPoints_basic, G.pre_basic] at hh
  obtain ⟨-, u, _, rfl⟩ := hh
  exact ⟨⟨u, k ((G.pullback_basic t p).subset ⟨u.property, hz⟩)⟩, rfl⟩

lemma of_unionSmooth {S} (h : UnionSmooth (pieces X) x S) :
    ∃ D : SmoothNeighborhood x, S = openPoints D.u := by
  let B := {U : LocusOpens x | IsSmooth U ∧ openPoints U ⊆ S}
  have e : S = openPoints (sSup B) := by
    ext y
    constructor
    · intro hy
      obtain ⟨w, ⟨z, rfl⟩, hw⟩ := h.local_piece y hy
      obtain ⟨U, f, m, s⟩ := local_window w z
      exact openPoints_mono (le_sSup (show U ∈ B from ⟨f, s.trans hw⟩)) m
    rintro ⟨a, ha, k⟩
    obtain ⟨U, hu, m⟩ := TopologicalSpace.Opens.mem_sSup.mp ha
    exact hu.2 ⟨a, m, k⟩
  exact ⟨⟨sSup B, isSmooth_iff.mpr (sSup_le fun _ hu => isSmooth_iff.mp hu.1), e.subset h.mem⟩, e⟩

lemma hasMark (x : Points X) :
    ∃ y : Points (closureScheme x), (supportClosure x).imm.an (pin P) y = x :=
  range_closureScheme.symm.subset (fun _ _ => id)

def liftedPoint (x : Points X) : Points (closureScheme x) := (hasMark x).choose

lemma map_liftedPoint : (supportClosure x).imm.an (pin P) (liftedPoint x) = x :=
  (hasMark x).choose_spec

lemma supp_liftedPoint : (supportClosure x).imm.hom (supp (liftedPoint x)) = supp x :=
  congrArg supp map_liftedPoint

lemma isGenericPoint_liftedPoint : IsGenericPoint (supp (liftedPoint x)) univ := by
  rw [IsGenericPoint, (supportClosure x).imm.hom.isEmbedding.isInducing.closure_eq_preimage_closure_image,
    image_singleton, supp_liftedPoint, preimage_eq_univ_iff,
    (supportClosure x).range_imm]
  exact subset_rfl

lemma isIntegral_closureScheme (x : Points X) : AlgebraicGeometry.IsIntegral (closureScheme x).X :=
  have : IrreducibleSpace (closureScheme x).X :=
    (irreducibleSpace_def _).mpr isGenericPoint_liftedPoint.isIrreducible
  isIntegral_of_irreducibleSpace_of_isReduced _

lemma mem_openPoints_iff (U : LocusOpens x) : x ∈ openPoints U ↔ supp (liftedPoint x) ∈ U := by
  rw [openPoints, mem_preimage, ← supp_liftedPoint,
    (supportClosure x).imm.hom.isEmbedding.injective.mem_set_image]
  rfl

def smoothNeighborhood (x : Points X) : SmoothNeighborhood x where
  u := main x
  smooth := isSmooth_iff.mpr le_rfl
  mem := (mem_openPoints_iff _).mpr (by
    have := isIntegral_closureScheme x
    rw [isGenericPoint_liftedPoint.eq (genericPoint_spec _)]
    exact (closureScheme x).π.genericPoint_mem_smoothLocus_of_perfectField)

variable {H : Type} [Group H] (ρ : FundamentalGroup (Points X) x →* H)

namespace SmoothNeighborhood

def image (D : SmoothNeighborhood x) : Subgroup H :=
  (ρ.comp (FundamentalGroup.mapOfEq (⟨_, continuous_subtype_val⟩ :
    C(openPoints D.u, Points X)) (x := ⟨x, D.mem⟩) rfl)).range

lemma image_actions (D : SmoothNeighborhood x) :
    (D.image ρ : Set H) = UnionSmooth.actions ρ D.mem := rfl

lemma image_eq (D E : SmoothNeighborhood x) : D.image ρ = E.image ρ :=
  SetLike.coe_injective ((SmoothLocusOpen.to_union D.globalSmooth).actions_eq (SmoothLocusOpen.to_union E.globalSmooth) _)

lemma lift (D : SmoothNeighborhood x) :
    ∃ y, (openMap D.u).an (pin P) y = x :=
  (range_openMap _).symm.subset D.mem

lemma image_openMap (D : SmoothNeighborhood x) {y} (hy : (openMap D.u).an (pin P) y = x) :
    (ρ.comp (FundamentalGroup.mapOfEq ((openMap D.u).an (pin P)) hy)).range = D.image ρ := by
  let e : Points (openSubscheme D.u) ≃ₜ openPoints D.u :=
    (isEmbedding_openMap D.u).toHomeomorph.trans (.setCongr (range_openMap D.u))
  let f : C(Points (openSubscheme D.u), openPoints D.u) := ⟨e, e.continuous⟩
  apply SetLike.coe_injective
  refine UnionSmooth.range_comp_subset ρ D.mem f y hy ?_
  let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e.toHomotopyEquiv
  exact E.fullyFaithfulFunctor.map_surjective (X := FundamentalGroupoid.mk y) (Y := FundamentalGroupoid.mk y)

end SmoothNeighborhood

/-- Monodromy image on the locus. -/
def monodromyImage : Subgroup H := (smoothNeighborhood x).image ρ

lemma SmoothNeighborhood.monodromyImage_openMap (D : SmoothNeighborhood x) {y} (hy : (openMap D.u).an (pin P) y = x) :
    (ρ.comp (FundamentalGroup.mapOfEq ((openMap D.u).an (pin P)) hy)).range = monodromyImage ρ :=
  (D.image_openMap ρ hy).trans (D.image_eq ρ _)

lemma monodromyImage_window (w : Window (pieces X) x) :
    monodromyImage ρ = (ρ.comp (FundamentalGroup.mapOfEq w.map w.map_base)).range :=
  SetLike.coe_injective ((SmoothLocusOpen.to_union (smoothNeighborhood x).globalSmooth).actions_window w ρ)

def Presentation.window (G : Presentation V) {t : G.dom} (e : G.eval t = x)
    {U} (h : SmoothOpen P t.val U) : Window (pieces X) x :=
  ⟨G.piece, ⟨V, G, rfl⟩, t, e, U, h⟩

end OAI.NumberTheory.Transcendence.IteratedPeriods.AffineCharts
