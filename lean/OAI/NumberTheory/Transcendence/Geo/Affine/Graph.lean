module

public import OAI.NumberTheory.Transcendence.Geo.Point.Sub
public import OAI.NumberTheory.Transcendence.Geo.Point.AffSpace
public import OAI.NumberTheory.Transcendence.Geo.Point.ProdProperty
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! # Affine graph construction

An affine closed pair `(X,Y)` can be excised inside a pair `(W,P)`
of closed subschemes in affine space with `P` itself an affine space:
take the union of a graph embedding of X with a linear space cutting Y.

Includes lemmas about closed unions and equations for affine pairs.
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry.SFT

universe u

variable {S : Scheme.{u}} {X Y Z : SFT S}

section
open Limits

/-- Closed union in `SFT`. -/
lemma exists_union (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsClosedImmersion f.hom] [IsClosedImmersion g.hom] :
    ∃ (W : SFT S) (a : X ⟶ W) (b : Y ⟶ W) (i : W ⟶ Z),
      IsClosedImmersion i.hom ∧ a ≫ i = f ∧ b ≫ i = g ∧
      ∀ w : W.X, w ∈ Set.range a.hom ∨ w ∈ Set.range b.hom := by
  let h := coprod.desc f.hom g.hom
  have : IsFinite h := by unfold h; infer_instance
  have : IsSFT h.imageι := {}
  let W : SFT S := ⟨h.image, h.imageι ≫ Z.π⟩
  let a : X ⟶ W :=
    ⟨coprod.inl ≫ h.toImage, by
      change _ ≫ h.imageι ≫ Z.π = _
      simp [h]⟩
  let b : Y ⟶ W :=
    ⟨coprod.inr ≫ h.toImage, by
      change _ ≫ h.imageι ≫ Z.π = _
      simp [h]⟩
  refine ⟨W, a, b, ⟨h.imageι, rfl⟩, inferInstanceAs (IsClosedImmersion h.imageι),
    Hom.ext ?_, Hom.ext ?_, ?_⟩
  · simp [a, h]
  · simp [b, h]
  · intro w
    obtain ⟨z, rfl⟩ := h.toImage.surjective w
    have hh : z ∈ Set.range (coprod.inl : X.X ⟶ X.X ⨿ Y.X) ∪
        Set.range (coprod.inr : Y.X ⟶ X.X ⨿ Y.X) :=
      (isCompl_range_inl_inr X.X Y.X).codisjoint.top_le trivial
    rcases hh with ⟨x, rfl⟩|⟨y, rfl⟩
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨y, rfl⟩

end

open Scheme Scheme.IdealSheafData

/-- Realize an affine closed subscheme as the simultaneous zeros of
finitely many equations, expressed by test morphisms. -/
lemma exists_affine_equations (f : Y ⟶ X) [IsClosedImmersion f.hom]
    [IsAffine X.X] [IsLocallyNoetherian S] :
    ∃ (n : Type u) (_ : Finite n) (v : n → Γ(X.X, ⊤)),
      ∀ (T : Scheme.{u}) (g : T ⟶ X.X), (∃ h, h ≫ f.hom = g) ↔ ∀ i, g.appTop (v i) = 0 := by
  have : IsNoetherianRing Γ(X.X, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨_, isAffineOpen_top X.X⟩
  obtain ⟨v, hv⟩ := IsNoetherian.noetherian (RingHom.ker f.hom.appTop.hom)
  refine ⟨v, inferInstance, Subtype.val, ?_⟩
  intro T g
  constructor
  · rintro ⟨h, rfl⟩ i
    have he : i.val ∈ RingHom.ker f.hom.appTop.hom :=
      hv ▸ Submodule.subset_span i.property
    have he' : f.hom.appTop i.val = 0 := he
    change h.appTop (f.hom.appTop i.val) = 0
    rw [he', map_zero]
  · intro h
    have hk : f.hom.ker ≤ g.ker := by
      rw [ker_of_isAffine, ker_of_isAffine]
      refine equivOfIsAffine.symm.map_le_map_iff'.mpr ?_
      rw [← hv]
      exact Submodule.span_le.mpr (fun x hx => h ⟨x, hx⟩)
    exact ⟨_, IsClosedImmersion.lift_fac _ _ hk⟩

/-- The affine graph construction. Factor an affine closed pair
into a closed triple with affine spaces as its two outside terms,
by a morphism of closed pairs having an excision (closed cover)
square. -/
lemma exists_affine_graph [IsAffine S] [IsLocallyNoetherian S]
    (f : Y ⟶ X) [IsClosedImmersion f.hom] [IsAffine X.X] :
    ∃ (n m : Type u) (_ : Finite n) (_ : Finite m)
      (W : SFT S) (b : affSpace n S ⟶ W) (i : W ⟶ affSpace m S)
      (a : X ⟶ W) (c : Y ⟶ affSpace n S),
      IsClosedImmersion b.hom ∧ IsClosedImmersion i.hom ∧
      IsClosedImmersion a.hom ∧ IsPullback f.hom c.hom a.hom b.hom ∧
      ∀ w : W.X, w ∈ Set.range a.hom ∨ w ∈ Set.range b.hom := by
  obtain ⟨n, _, p, hp⟩ := X.exists_closedImmersion_affSpace
  obtain ⟨k, _, v, hv⟩ := exists_affine_equations f
  let P := affSpace n S
  let Q := affSpace k S
  let g : X ⟶ Q := X.toAffSpace v
  let z : P ⟶ Q := P.toAffSpace 0
  let A : X ⟶ P.prod Q := pair p g
  let B : P ⟶ P.prod Q := pair (𝟙 _) z
  have : IsClosedImmersion A.hom := isClosedImmersion_pair_left _ _
  have : IsClosedImmersion B.hom := isClosedImmersion_pair_left _ _
  obtain ⟨W, a, b, i, hi, ha, hb, cover⟩ := exists_union A B
  have hac := isClosedImmersion_of_comp a i (by rwa [ha])
  have hbc := isClosedImmersion_of_comp b i (by rwa [hb])
  let c := f ≫ p
  have hfc : f ≫ a = c ≫ b := by
    have hm : Mono i := (forget S).mono_of_mono_map (by change Mono i.hom; infer_instance)
    rw [← cancel_mono i, Category.assoc, Category.assoc, ha, hb]
    apply prod_ext
    · simp [A, B, c,P]
    · simp only [A, B, Category.assoc, pair_snd]
      apply affSpace_ext
      simpa [g, z,P] using (hv _ f.hom).mp ⟨𝟙 _, Category.id_comp _⟩
  have pb : IsPullback f.hom c.hom a.hom b.hom := by
    have comm := congrArg Hom.hom hfc
    rw [comp_hom, comp_hom] at comm
    refine .mk' comm (fun _ _ _ h _ => (cancel_mono _).mp h) ?_
    intro T x y hxy
    have exy : x ≫ g.hom = y ≫ z.hom := by
      have := congrArg (· ≫ (i ≫ snd _ _).hom) hxy
      simpa only [Category.assoc, ← comp_hom,
        show a ≫ i ≫ snd _ _ = g by rw [← Category.assoc, ha]; exact pair_snd ..,
        show b ≫ i ≫ snd _ _ = z by rw [← Category.assoc, hb]; exact pair_snd ..] using this
    have h0 (j : k) : x.appTop (v j) = 0 := by
      have h : x.appTop (g.affCoord j) = y.appTop (z.affCoord j) :=
        congrArg (fun l => Scheme.Hom.appTop l (AffineSpace.coord _ j)) exy
      simpa [g, z] using h
    obtain ⟨l, hl⟩ := (hv T x).mpr h0
    refine ⟨l, hl, ?_⟩
    rw [← cancel_mono b.hom, Category.assoc, ← comm, ← Category.assoc, hl, hxy]
  let e : affSpace (n ⊕ k) S ≅ P.prod Q := affSpaceSumIso n k S
  refine ⟨n, n ⊕ k, inferInstance, inferInstance, W, b, i ≫ e.inv, a, c,
    hbc, ?_, hac, pb, cover⟩
  rw [comp_hom]
  infer_instance

end AlgebraicGeometry.SFT
