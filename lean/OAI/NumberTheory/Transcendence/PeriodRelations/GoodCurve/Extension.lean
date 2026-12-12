module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Point.Density
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

/-!
# Geometry: extending maps and quasi-projectivity of smooth curves

For good reduction of path objects (P7).
-/

open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.PeriodRelations.GoodCurve

section Extend

variable {X Y S : Scheme.{0}} [IsIntegral X] (a : X ⟶ S) (b : Y ⟶ S) [IsProper b]

private lemma valuative (R K : CommRingCat.{0}) [IsDomain R] [ValuationRing R]
    (h : IsField K) [Algebra R K] [IsFractionRing R K]
    (u : Spec R ⟶ S) (v : Spec K ⟶ Y)
    (e : v ≫ b = Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ u) :
    ∃ g, Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ g = v ∧ g ≫ b = u := by
  let := h.toField
  let sq : ValuativeCommSq b :=
    { R := R, K := K, i₁ := v, i₂ := u, commSq := ⟨e⟩ }
  have : IsProper b := inferInstance
  rw [IsProper.eq_valuativeCriterion] at this
  obtain ⟨⟨l,hl,hr⟩⟩ := (ValuativeCriterion.existence this.1.1.1 sq).exists_lift
  exact ⟨l,hl,hr⟩

private lemma domain (f : Scheme.PartialMap X Y)
    (comm : f.hom ≫ b = f.domain.ι ≫ a)
    (x : X) [ValuationRing (X.presheaf.stalk x)] :
    x ∈ f.toRationalMap.domain := by
  let r : X.presheaf.stalk x ⟶ X.functionField :=
    X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial)
  have h : f.fromFunctionField ≫ b = Spec.map r ≫ X.fromSpecStalk x ≫ a := by
    unfold Scheme.PartialMap.fromFunctionField Scheme.PartialMap.fromSpecStalkOfMem
    rw [Category.assoc, comm, Scheme.Opens.fromSpecStalkOfMem_ι_assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc]
  obtain ⟨φ,hl,hr⟩ := valuative b (X.presheaf.stalk x) X.functionField
    (Field.toIsField _) (X.fromSpecStalk x ≫ a) f.fromFunctionField h
  change Spec.map r ≫ φ = f.fromFunctionField at hl
  change φ ≫ b = X.fromSpecStalk x ≫ a at hr
  rw [Scheme.RationalMap.mem_domain]
  obtain ⟨U,hx,g,h,-⟩ := spread_out_of_isGermInjective' a b φ hr
  have hd : Dense (U : Set X) := U.isOpen.dense ⟨x,hx⟩
  refine ⟨⟨U,hd,g⟩,hx,Scheme.RationalMap.eq_of_fromFunctionField_eq _ _ ?_⟩
  have hy : genericPoint X ∈ U := by
    exact ((genericPoint_spec X).specializes (y := x) trivial).mem_open U.isOpen hx
  change U.fromSpecStalkOfMem _ hy ≫ g = f.fromFunctionField
  rw [← hl, h, ← Category.assoc]
  congr 1
  rw [← cancel_mono U.ι, Category.assoc, U.fromSpecStalkOfMem_ι,
    U.fromSpecStalkOfMem_ι, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]

private lemma extend_aux [S.IsSeparated]
    (v : ∀ x : X, ValuationRing (X.presheaf.stalk x))
    (f : Scheme.PartialMap X Y) (comm : f.hom ≫ b = f.domain.ι ≫ a) :
    ∃ g : X ⟶ Y, f.domain.ι ≫ g = f.hom := by
  have : Y.IsSeparated := ⟨by rw [← terminal.comp_from b]; infer_instance⟩
  let F := f.toRationalMap.toPartialMap
  have hd : F.domain = ⊤ := top_unique fun x _ => @domain _ _ _ _ a b _ f comm x (v x)
  have : IsIso F.domain.ι := by rw [hd, ← Scheme.topIso_hom]; infer_instance
  refine ⟨inv F.domain.ι ≫ F.hom, ?_⟩
  have le : f.domain ≤ F.domain := f.le_domain_toRationalMap
  rw [← X.homOfLE_ι le, Category.assoc, IsIso.hom_inv_id_assoc]
  exact f.toPartialMap_toRationalMap_restrict

private lemma extend_aux' [S.IsSeparated]
    (v : ∀ x : X, ValuationRing (X.presheaf.stalk x))
    {U : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] [IsDominant j]
    (f : U ⟶ Y) (comm : f ≫ b = j ≫ a) :
    ∃ g : X ⟶ Y, j ≫ g = f ∧ g ≫ b = a := by
  obtain ⟨g,h⟩ := extend_aux a b v
    ⟨j.opensRange,j.denseRange,j.isoOpensRange.inv ≫ f⟩ (by
      dsimp only
      rw [← cancel_epi j.isoOpensRange.hom, Category.assoc, Iso.hom_inv_id_assoc,
        comm, Scheme.Hom.isoOpensRange_hom_ι_assoc])
  change j.opensRange.ι ≫ g = j.isoOpensRange.inv ≫ f at h
  have hg : j ≫ g = f := by
    rw [← j.isoOpensRange_hom_ι, Category.assoc, h, Iso.hom_inv_id_assoc]
  have := IsSchemeTheoreticallyDominant.of_isDominant j
  refine ⟨g, hg, IsSchemeTheoreticallyDominant.ext (terminal.from S) (by ext) j ?_⟩
  rw [← Category.assoc,hg,comm]

end Extend

variable {X Y : Scheme.{0}} {k : Type} [Field k]

public theorem valuation_stalk (a : X ⟶ Sp k) [d : SmoothOfRelativeDimension 1 a]
    (x : X) [IsDomain (X.Os x)] : ValuationRing (X.Os x) := by
  obtain ⟨_,dim⟩ := Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp d
  have := (a.smoothAt x).isRegularLocalRing
  apply ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (X.Os x)).out 6 2).mp
  change IsLocalRing.embeddingDim (X.Os x) ≤ 1
  rw [← Nat.cast_le (α := ℕ∞), ← Scheme.coheight_of_regular x, ← dim x, a.rdim_eq]
  exact le_add_self

/-- Extending across missing points of the source. -/
public theorem extend (a : X ⟶ Sp k) [d : SmoothOfRelativeDimension 1 a]
    [ConnectedSpace X] (b : Y ⟶ Sp k) [IsProper b]
    {U : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] [IsDominant j]
    (f : U ⟶ Y) (comm : f ≫ b = j ≫ a) :
    ∃ g : X ⟶ Y, j ≫ g = f ∧ g ≫ b = a := by
  obtain ⟨_,_⟩ := Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp d
  have := a.isIntegral_of_smooth
  exact extend_aux' a b (fun x =>
    have := (a.smoothAt x).isDomain
    valuation_stalk a x) j f comm

private lemma mono_open (f : X ⟶ Y)
    [Flat f] [LocallyOfFinitePresentation f] [IsSeparated f]
    {U : Scheme.{0}} (i : U ⟶ X) [IsOpenImmersion i]
    [QuasiCompact i] [IsSchemeTheoreticallyDominant i] [Mono (i ≫ f)] :
    IsOpenImmersion f := by
  let a := pullback.fst f f
  let b := pullback.snd f f
  let c := pullback.snd i a
  let d := pullback.snd i (c ≫ b)
  have h : a = b := by
    refine IsSchemeTheoreticallyDominant.ext f pullback.condition (d ≫ c) ?_
    have h1 : c ≫ a = pullback.fst i a ≫ i := pullback.condition.symm
    have hu : (d ≫ c) ≫ a = (d ≫ pullback.fst i a) ≫ i := by
      rw [Category.assoc,h1,Category.assoc]
    have hv : (d ≫ c) ≫ b = pullback.fst i (c ≫ b) ≫ i := by
      rw [Category.assoc]; exact pullback.condition.symm
    rw [hu,hv]
    congr 1
    rw [← cancel_mono (i ≫ f), ← Category.assoc, ← hu,
      ← Category.assoc (pullback.fst i _), ← hv, Category.assoc,
      pullback.condition, Category.assoc _ b]
  have : Mono f :=
    ⟨fun g h' comm => by
      simpa only [a,b,pullback.lift_fst,pullback.lift_snd] using congrArg (pullback.lift g h' comm ≫ ·) h⟩
  exact IsOpenImmersion.of_flat_of_mono _

private lemma open_dense (f : X ⟶ Y)
    [IsSchemeTheoreticallyDominant f] [IsImmersion f] [QuasiCompact f] :
    IsOpenImmersion f := by
  have : IsSchemeTheoreticallyDominant f.imageι :=
    ⟨f.ker_imageι.trans f.ker_eq_bot⟩
  have := IsSchemeTheoreticallyDominant.isIso f.imageι
  rw [← f.toImage_imageι]
  infer_instance

private lemma local_immersion (f : X ⟶ Y) [IsSeparated f] [IsIntegral X]
    [AlgebraicGeometry.IsNoetherian X] {ι : Type} (U : ι → X.Opens)
    (cover : ⨆ i, U i = ⊤)
    (den : ∀ i, IsDominant (U i).ι) (imm : ∀ i, IsImmersion ((U i).ι ≫ f)) :
    IsImmersion f := by
  have dom (i : ι) : IsSchemeTheoreticallyDominant (U i).ι := .of_isDominant _
  have o (i : ι) : IsOpenImmersion ((U i).ι ≫ f.toImage) := by
    have : IsImmersion ((U i).ι ≫ f.toImage) := by
      rw [← IsImmersion.comp_iff _ f.imageι, Category.assoc, f.toImage_imageι]
      exact imm _
    exact open_dense _
  have : IsSeparated (f.toImage ≫ f.imageι) := by rw [f.toImage_imageι]; infer_instance
  have := IsSeparated.of_comp f.toImage f.imageι
  have : IsZariskiLocalAtSource @Flat.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Flat)
  have : IsZariskiLocalAtSource @LocallyOfFinitePresentation.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FinitePresentation)
  have : Flat f.toImage :=
    IsZariskiLocalAtSource.of_iSup_eq_top (P := @Flat) U cover (fun _ => inferInstance)
  have : LocallyOfFinitePresentation f.toImage :=
    IsZariskiLocalAtSource.of_iSup_eq_top (P := @LocallyOfFinitePresentation) U cover
      (fun _ => inferInstance)
  have : genericPoint X ∈ ⨆ i, U i := by rw [cover]; trivial
  obtain ⟨i,_⟩ := TopologicalSpace.Opens.mem_iSup.mp this
  have := mono_open f.toImage (U i).ι
  rw [← f.toImage_imageι]
  infer_instance

private lemma hit_all [ConnectedSpace X] (a : X ⟶ Sp k)
    [d : SmoothOfRelativeDimension 1 a] (U : X → X.Opens)
    (den : ∀ x, IsDominant (U x).ι)
    (aff : ∀ x, IsAffine (U x).toScheme) (s : Finset X) :
    ∃ (Y : Scheme.{0}) (b : Y ⟶ Sp k) (g : X ⟶ Y), g ≫ b = a ∧ IsProjective b ∧
      ∀ x ∈ s, IsImmersion ((U x).ι ≫ g) := by
  classical
  obtain ⟨_,_⟩ := Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp d
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨_, 𝟙 _, a, Category.comp_id _, MorphismProperty.id_mem (W := @IsProjective) _, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨Y,b,g,w,_,h⟩ := ih
    have := IsQuasiProjective.of_affine ((U x).ι ≫ a)
    obtain ⟨ι,_,f,hf⟩ := IsQuasiProjective.embedding (f := (U x).ι ≫ a)
    obtain ⟨g',hg',w'⟩ := extend a prod.fst (U x).ι (prod.lift (_ ≫ a) f) (prod.lift_fst _ _)
    let b' : Sp k ⨯ PSpace ι ⟶ Sp k := prod.fst
    let l : X ⟶ pullback b b' := pullback.lift g g' (w.trans w'.symm)
    refine ⟨_, pullback.fst b b' ≫ b, l, (pullback.lift_fst_assoc ..).trans w, ?_, ?_⟩
    · exact IsProjective.comp _ _
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|hys
    · refine @IsImmersion.of_comp _ _ _ _ (pullback.snd ..) ?_
      rwa [Category.assoc, pullback.lift_snd, hg']
    · refine @IsImmersion.of_comp _ _ _ _ (pullback.fst ..) ?_
      rw [Category.assoc, pullback.lift_fst]
      exact h y hys

/-- Smooth connected separated curve ⇒ quasi-projective. We extend a projective-space
embedding of each of finitely many charts, and take the joint map to a product. Each
chart embeds in the image closure, thus actually with open image there; this and
separatedness give global immersion. -/
public theorem quasiProjective (a : X ⟶ Sp k) [d : SmoothOfRelativeDimension 1 a]
    [IsSeparated a] [QuasiCompact a] [ConnectedSpace X] :
    IsQuasiProjective a := by
  obtain ⟨_,_⟩ := Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp d
  have := a.isIntegral_of_smooth
  have := QuasiCompact.compactSpace_of_compactSpace a
  have : AlgebraicGeometry.IsNoetherian X := { LocallyOfFiniteType.isLocallyNoetherian a with }
  choose U aff mem _ using fun x : X =>
    exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
  have den (x : X) : IsDominant (U x).ι := by
    constructor
    unfold DenseRange
    rw [Scheme.Opens.range_ι]
    exact (U x).isOpen.dense ⟨x,mem x⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set X))
    (fun x => (U x).isOpen) (fun x _ => by rw [Set.mem_iUnion]; exact ⟨x,mem x⟩)
  obtain ⟨Y,b,g,w,_,h⟩ := hit_all a U den aff s
  have : IsSeparated (g ≫ b) := by rw [w]; infer_instance
  have := IsSeparated.of_comp g b
  have hi : IsImmersion g := by
    refine local_immersion g (fun i : s => U i) (top_unique ?_)
      (fun i => den i) (fun i => h i i.property)
    intro x _
    obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i,hi⟩,hx⟩
  have := IsProjective.isQuasiProjective b
  have := IsQuasiProjective.of_isImmersion g
  rw [← w]
  exact IsQuasiProjective.comp _ _

end OAI.NumberTheory.Transcendence.PeriodRelations.GoodCurve
