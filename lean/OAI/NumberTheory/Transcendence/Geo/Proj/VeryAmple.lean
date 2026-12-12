module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Ample

import OAI.NumberTheory.Transcendence.Geo.Proj.Segre
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-!
# Very ampleness criterion using generators of affine section rings

Also: immersion if immersion locally around each point in the image.
Tensor products and powers of very ample line bundles.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry

theorem IsImmersion.of_forall_exists_mem {X Y : Scheme} (f : X ⟶ Y)
    (h : ∀ x : X, ∃ V : Y.Opens, f x ∈ V ∧ IsImmersion (f ∣_ V)) :
    IsImmersion f := by
  choose V hv hi using h
  let W := ⨆ x, V x
  have hW : ⊤ ≤ f ⁻¹ᵁ W := fun x _ => (le_iSup V x) (hv x)
  let g := W.liftHom f hW
  have e : g ≫ W.ι = f := W.liftHom_ι f hW
  have : IsImmersion g := by
    apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    intro y
    obtain ⟨x, hx⟩ := TopologicalSpace.Opens.mem_iSup.mp y.property
    have h : IsImmersion (g ∣_ W.ι ⁻¹ᵁ V x ≫ W.ι ∣_ V x) := by
      rw [← morphismRestrict_comp]
      change IsImmersion ((g ≫ W.ι) ∣_ V x)
      rw [e]
      exact hi x
    exact ⟨_, hx, IsImmersion.of_comp _ (W.ι ∣_ V x)⟩
  rw [← e]
  infer_instance

theorem IsClosedImmersion.restrict_of_affine {X Y : Scheme} (f : X ⟶ Y)
    {U : X.Opens} {V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (e : U = f ⁻¹ᵁ V) (h : Function.Surjective (f.appLE V U e.le)) :
    IsClosedImmersion (f ∣_ V) := by
  subst U
  have : IsAffine V := hV
  have : IsAffine (f ⁻¹ᵁ V) := hU
  apply of_surjective_of_isAffine
  rw [morphismRestrict_appTop]
  rw [Scheme.Hom.appLE_eq_app] at h
  have h' : Function.Surjective (f.app (V.ι ''ᵁ ⊤)) := by rwa [Scheme.Opens.ι_image_top]
  suffices ∀ {A : CommRingCat} (g : _ ⟶ A), IsIso g →
      Function.Surjective (f.app (V.ι ''ᵁ ⊤) ≫ g) by
    exact this _ (inferInstanceAs (IsIso (X.presheaf.map (eqToHom _).op)))
  intro A g hg
  exact (ConcreteCategory.bijective_of_isIso g).2.comp h'

variable {X Y S : Scheme.{0}}

/-- A set of generators of the section algebra over the base. -/
def Scheme.Hom.SectionGenerators (f : X ⟶ S) (U : X.Opens) (B : Set Γ(X, U)) : Prop :=
  ∀ A : Subring Γ(X, U), (∀ a, f.appLE ⊤ U le_top a ∈ A) → B ⊆ A → ∀ b, b ∈ A

theorem Scheme.Hom.exists_sectionGenerators (f : X ⟶ S) [LocallyOfFiniteType f] [IsAffine S]
    {U : X.Opens} (hU : IsAffineOpen U) :
    ∃ B : Finset Γ(X, U), f.SectionGenerators U B := by
  let := (f.appLE ⊤ U le_top).hom.toAlgebra
  have : Algebra.FiniteType Γ(S, ⊤) Γ(X, U) := f.finiteType_appLE (isAffineOpen_top _) hU _
  obtain ⟨B, e⟩ := Algebra.FiniteType.out (R := Γ(S, ⊤)) (A := Γ(X, U))
  refine ⟨B, fun A hA hB b => ?_⟩
  let D : Subalgebra Γ(S, ⊤) Γ(X, U) := { A with algebraMap_mem' := hA }
  have : ⊤ ≤ D := by rw [← e]; exact Algebra.adjoin_le hB
  exact this Algebra.mem_top

theorem Scheme.Hom.mem_range_appLE_comp (p : X ⟶ Y) (q : Y ⟶ S) {f : X ⟶ S}
    {W : S.Opens} {V : Y.Opens} {U : X.Opens} (hv : V ≤ q ⁻¹ᵁ W) (hu : U ≤ p ⁻¹ᵁ V)
    (e : p ≫ q = f) (hw : U ≤ f ⁻¹ᵁ W) (a : Γ(S, W)) :
    f.appLE W U hw a ∈ (p.appLE V U hu).hom.range := by
  subst f
  exact ⟨q.appLE W V hv a, ConcreteCategory.congr_hom (p.appLE_comp_appLE q W V U hv hu) a⟩

theorem PSpace.HasCoords.isClosedImmersion_restrict {ι : Type} {g : X ⟶ PSpace ι}
    {s : ι → X.Raw} (h : HasCoords g s)
    {f : X ⟶ S} [IsAffine S] {U : X.Opens} (hU : IsAffineOpen U)
    {B : Set Γ(X, U)} (hb : f.SectionGenerators U B)
    (i : ι) (hi : X.unitOpen (s i) = U)
    (hs : ∀ b ∈ B, ∃ j, ∀ x, ∀ hx : x ∈ U, s i x * X.germOs U x hx b = s j x) :
    IsClosedImmersion (prod.lift f g ∣_ relChart S i) := by
  have hw : U ≤ g ⁻¹ᵁ chart i := (hi.symm.trans (h.preimage_chart i).symm).le
  have e : U = prod.lift f g ⁻¹ᵁ relChart S i := by
    rw [relChart, ← Scheme.Hom.comp_preimage, prod.lift_snd, h.preimage_chart, hi]
  apply IsClosedImmersion.restrict_of_affine _ hU (isAffineOpen_relChart S i) e
  refine hb ((prod.lift f g).appLE _ _ e.le).hom.range
    ((prod.lift f g).mem_range_appLE_comp prod.fst le_top e.le (prod.lift_fst _ _) _) ?_
  intro b hmem
  obtain ⟨j, hj⟩ := hs b hmem
  have : g.appLE _ _ hw (ratio i j) = b := by
    refine X.germOs_ext fun x hx => ?_
    exact ((h.mem_chart i x).mp (hw hx)).isRegular.left
      ((h.mul_appLE_ratio i j hw x hx).trans (hj x hx).symm)
  rw [← this]
  exact (prod.lift f g).mem_range_appLE_comp prod.snd le_rfl e.le (prod.lift_snd _ _) hw _

end AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {X S : Scheme.{0}} {L : X.Line} {f : X ⟶ S}

/-- "The ratios with denominator s give a closed embedding on U=D(s)".
Sufficient, not necessary. -/
def EmbedsChart (L : X.Line) (f : X ⟶ S) (s : X.Raw) : Prop :=
  ∃ U : X.Opens, X.unitOpen s = U ∧ IsAffineOpen U ∧
    ∃ B : Finset Γ(X, U), f.SectionGenerators U B ∧
    ∀ b ∈ B, ∃ t : X.Raw, L.Reg t ∧ ∀ x, ∀ hx : x ∈ U, s x * X.germOs U x hx b = t x

/-- A criterion for very ampleness over an affine. -/
theorem isVeryAmple_of_embedsChart [IsAffine S] [CompactSpace X]
    (h : ∀ x : X, ∃ s : X.Raw, L.Reg s ∧ IsUnit (s x) ∧ L.EmbedsChart f s) :
    L.IsVeryAmple f := by
  obtain ⟨ι, _, s, hs, h⟩ := exists_generates_of_forall _ h
  choose U e aff B hb ht using h
  have ht' (i : ι) (b : B i) := ht i b b.property
  choose t hr eq using ht'
  let v : ι ⊕ (Σ i, B i) → X.Raw := Sum.elim s (fun p => t p.1 p.2)
  have hv : L.Generates v := by
    constructor
    · exact fun | .inl i => hs.reg i | .inr p => hr p.1 p.2
    · exact fun x => let ⟨i, hi⟩ := hs.exists_isUnit x; ⟨.inl i, hi⟩
  refine isVeryAmple_iff.mpr ⟨_, inferInstance, v, hv,
    IsImmersion.of_forall_exists_mem _ fun x => ?_⟩
  obtain ⟨i, hi⟩ := hs.exists_isUnit x
  have := hv.hasCoords.isClosedImmersion_restrict (aff i) (hb i) (.inl i) (e i)
    (fun b hmem => ⟨.inr ⟨i, ⟨b, hmem⟩⟩, eq i ⟨b, hmem⟩⟩)
  refine ⟨PSpace.relChart S (.inl i), ?_, inferInstance⟩
  change x ∈ prod.lift f hv.hom ⁻¹ᵁ PSpace.relChart S (.inl i)
  rw [PSpace.relChart, ← Scheme.Hom.comp_preimage, prod.lift_snd]
  exact (hv.hasCoords.mem_chart (.inl i) x).mpr hi

/-! ## Segre -/

variable {M : X.Line}

set_option backward.isDefEq.respectTransparency.types false in
theorem isVeryAmple_of_mul {ι κ : Type} [Finite ι] [Finite κ]
    {a : X ⟶ PSpace ι} {b : X ⟶ PSpace κ}
    (ea : (a.lineMap (PSpace.O1 ι)).Isomorphic L)
    (eb : (b.lineMap (PSpace.O1 κ)).Isomorphic M)
    (hi : IsImmersion (prod.lift f (prod.lift a b))) :
    (L * M).IsVeryAmple f := by
  refine ⟨ι × κ, inferInstance, prod.lift a b ≫ PSpace.segre ι κ, ?_, ?_⟩
  · have : IsImmersion (prod.map (𝟙 S) (PSpace.segre ι κ)) :=
      MorphismProperty.prod_map_mem (@IsImmersion : MorphismProperty Scheme) (by infer_instance) (by infer_instance)
    simpa using IsImmersion.comp (prod.lift f (prod.lift a b))
      (prod.map (𝟙 S) (PSpace.segre ι κ))
  · rw [Scheme.Hom.comp_lineMap]
    apply ((PSpace.lineMap_segre ι κ).pull _).trans
    rw [map_mul, ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap,
      ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap,
      prod.lift_fst, prod.lift_snd]
    exact ea.mul eb

theorem IsVeryAmple.mul_of_hom (h : L.IsVeryAmple f)
    {κ : Type} [Finite κ] {b : X ⟶ PSpace κ}
    (eb : (b.lineMap (PSpace.O1 κ)).Isomorphic M) :
    (L * M).IsVeryAmple f := by
  obtain ⟨ι, _, a, hi, ea⟩ := h
  apply isVeryAmple_of_mul ea eb
  have : IsImmersion (prod.lift f (prod.lift a b) ≫ prod.map (𝟙 S) prod.fst) := by
    simpa [prod.lift_fst]
  exact .of_comp _ (prod.map (𝟙 S) prod.fst)

theorem IsVeryAmple.mul_globallyGenerated [CompactSpace X]
    (h : L.IsVeryAmple f) (h' : M.GloballyGenerated) :
    (L * M).IsVeryAmple f :=
  let ⟨_, _, _, g⟩ := h'.exists_generates
  h.mul_of_hom g.hom_lineMap

theorem IsVeryAmple.mul (h : L.IsVeryAmple f) (h' : M.IsVeryAmple f) :
    (L * M).IsVeryAmple f :=
  let ⟨_, _, _, _, e⟩ := h'
  h.mul_of_hom e

theorem IsVeryAmple.pow (h : L.IsVeryAmple f) {n : ℕ} (hn : 0 < n) :
    (L ^ n).IsVeryAmple f := by
  induction n, hn using Nat.le_induction with
  | base => simpa
  | succ n _ ih => rw [pow_succ]; exact ih.mul h

set_option backward.isDefEq.respectTransparency.types false in
theorem IsVeryAmple.comp {Z : Scheme.{0}} {g : S ⟶ Z} {N : S.Line}
    (h : L.IsVeryAmple f) (h' : N.IsVeryAmple g) :
    (L * f.lineMap N).IsVeryAmple (f ≫ g) := by
  obtain ⟨ι, _, a, hi, ea⟩ := h
  obtain ⟨κ, _, b, hj, eb⟩ := h'
  rw [mul_comm]
  refine isVeryAmple_of_mul (a := f ≫ b)
    (by rw [Scheme.Hom.comp_lineMap]; exact eb.pull f) ea ?_
  have : IsImmersion (prod.map (prod.lift g b) (𝟙 (PSpace ι))) :=
    MorphismProperty.prod_map_mem (@IsImmersion : MorphismProperty Scheme) hj (by infer_instance)
  have e : prod.lift (f ≫ g) (prod.lift (f ≫ b) a) =
      prod.lift f a ≫ prod.map (prod.lift g b) (𝟙 _) ≫
        (Limits.prod.associator Z (PSpace κ) (PSpace ι)).hom := by
    simp
  rw [e]
  infer_instance

end OAI.NumberTheory.Transcendence.LineBundle
