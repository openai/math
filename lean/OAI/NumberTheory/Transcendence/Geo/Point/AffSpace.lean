module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import OAI.NumberTheory.Transcendence.Geo.Point.Cart

/-! # Relative affine space in SFT -/

@[expose] public section

open CategoryTheory

noncomputable section

namespace AlgebraicGeometry.SFT

universe u

/-- Relative affine space. -/
abbrev affSpace (n : Type u) (S : Scheme.{u}) [Finite n] : SFT S where
  X := 𝔸(n; S)
  π := 𝔸(n; S) ↘ S
  sft := {}

variable {S T : Scheme.{u}} {n m : Type u} [Finite n] [Finite m]
variable {X Y : SFT S}

def toAffSpace (X : SFT S) (v : n → Γ(X.X, ⊤)) : X ⟶ affSpace n S :=
  ⟨AffineSpace.homOfVector X.π v, AffineSpace.homOfVector_over ..⟩

lemma toAffSpace_hom (X : SFT S) (v : n → Γ(X.X, ⊤)) :
    (X.toAffSpace v).hom = AffineSpace.homOfVector X.π v := rfl

def Hom.affCoord (f : X ⟶ affSpace n S) (i : n) : Γ(X.X, ⊤) :=
  f.hom.appTop (AffineSpace.coord S i)

lemma affSpace_ext {f g : X ⟶ affSpace n S}
    (h : ∀ i, f.affCoord i = g.affCoord i) : f = g :=
  Hom.ext <| AffineSpace.hom_ext (f.over.trans g.over.symm) h

@[simp] lemma affCoord_id (i : n) :
    Hom.affCoord (𝟙 (affSpace n S)) i = AffineSpace.coord S i := rfl

@[simp] lemma affCoord_comp (f : X ⟶ Y) (g : Y ⟶ affSpace n S) (i : n) :
    Hom.affCoord (f ≫ g) i = f.hom.appTop (g.affCoord i) := rfl

@[simp] lemma affCoord_toAffSpace (X : SFT S) (v : n → Γ(X.X, ⊤)) :
    (X.toAffSpace v).affCoord = v :=
  funext (AffineSpace.homOfVector_appTop_coord X.π v)

@[simp] lemma toAffSpace_affCoord (f : X ⟶ affSpace n S) :
    X.toAffSpace f.affCoord = f :=
  affSpace_ext (by simp)

def Cart.affSpace (n : Type u) (u : S ⟶ T) [Finite n] :
    Cart u (affSpace n S) (affSpace n T) :=
  ⟨AffineSpace.map n u, AffineSpace.isPullback_map ..⟩

lemma Cart.affSpace_hom (u : S ⟶ T) : (affSpace n u).hom = AffineSpace.map n u := rfl

lemma Cart.comm_affSpace_iff {u : S ⟶ T} {Y : SFT T} (a : Cart u X Y)
    (f : X ⟶ SFT.affSpace n S) (g : Y ⟶ SFT.affSpace n T) :
    a.Comm (Cart.affSpace n u) f g ↔ ∀ i, f.affCoord i = a.hom.appTop (g.affCoord i) := by
  unfold Comm
  rw [affSpace_hom]
  constructor
  · intro h i
    unfold Hom.affCoord
    rw [← AffineSpace.map_appTop_coord u]
    exact congrArg (fun k => Scheme.Hom.appTop k (AffineSpace.coord T i)) h
  · intro h
    apply AffineSpace.hom_ext
    · rw [Category.assoc, AffineSpace.map_over, Category.assoc]
      change _ = a.hom ≫ g.hom ≫ (SFT.affSpace n T).π
      rw [g.over, a.over]
      exact f.over_assoc _
    · intro i
      change f.hom.appTop ((AffineSpace.map _ u).appTop _) = _
      rw [AffineSpace.map_appTop_coord]
      exact h i

def affReindex (σ : m → n) (S : Scheme.{u}) : affSpace n S ⟶ affSpace m S :=
  ⟨AffineSpace.reindex σ S, AffineSpace.reindex_over ..⟩

lemma affReindex_hom (σ : m → n) (S : Scheme.{u}) :
    (affReindex σ S).hom = AffineSpace.reindex σ S := rfl

@[simp] lemma affCoord_reindex (σ : m → n) (S : Scheme.{u}) (i : m) :
    (affReindex σ S).affCoord i = AffineSpace.coord S (σ i) :=
  AffineSpace.reindex_appTop_coord ..

lemma affCoord_comp_reindex (f : X ⟶ affSpace n S) (σ : m → n) (i : m) :
    Hom.affCoord (f ≫ affReindex σ S) i = f.affCoord (σ i) := by
  rw [affCoord_comp, affCoord_reindex]; rfl

lemma Cart.comm_affReindex (σ : m → n) (u : S ⟶ T) :
    (Cart.affSpace n u).Comm (Cart.affSpace m u) (affReindex σ S) (affReindex σ T) := by
  rw [comm_affSpace_iff]
  intro i
  rw [affCoord_reindex, affCoord_reindex, Cart.affSpace_hom,
    AffineSpace.map_appTop_coord]

section Embedding

private lemma surj_generators
    {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R B] (i : R →+* A) (f : A →+* B)
    (hf : ∀ r, f (i r) = algebraMap R B r)
    (t : Set B) (ht : Algebra.adjoin R t = ⊤)
    (ht' : ∀ b ∈ t, ∃ a, f a = b) : Function.Surjective f := by
  let := i.toAlgebra
  let g : A →ₐ[R] B := ⟨f, hf⟩
  have h : (⊤ : Subalgebra R B) ≤ g.range := by
    rw [← ht]
    exact Algebra.adjoin_le (fun b hb => ht' b hb)
  exact fun b => h (Algebra.mem_top)

/-- An affine SFT scheme over an affine base admits a closed embedding
in finite dimensional relative affine space. -/
lemma exists_closedImmersion_affSpace (X : SFT S)
    [IsAffine S] [IsAffine X.X] :
    ∃ (n : Type u) (_ : Finite n) (f : X ⟶ affSpace n S), IsClosedImmersion f.hom := by
  have h : X.π.appTop.hom.FiniteType :=
    HasRingHomProperty.appTop (@LocallyOfFiniteType) _ inferInstance
  let := X.π.appTop.hom.toAlgebra
  obtain ⟨⟨t, ht⟩⟩ := h
  let f := X.toAffSpace (fun x : t => x.val)
  refine ⟨t, inferInstance, f, IsClosedImmersion.of_surjective_of_isAffine _ ?_⟩
  refine surj_generators (affSpace t S).π.appTop.hom f.hom.appTop.hom ?_ t ht ?_
  · intro r
    exact congrArg (fun k => Scheme.Hom.appTop k r) f.over
  · intro b hb
    exact ⟨AffineSpace.coord S (⟨b, hb⟩ : t), AffineSpace.homOfVector_appTop_coord ..⟩

end Embedding

/-- Product of affine spaces via disjoint sum of coordinate sets. -/
def affSpaceSumIso (n m : Type u) (S : Scheme.{u}) [Finite n] [Finite m] :
    affSpace (n ⊕ m) S ≅ prod (affSpace n S) (affSpace m S) where
  hom := pair (affReindex Sum.inl _) (affReindex Sum.inr _)
  inv := toAffSpace _ (Sum.elim (fst _ _).affCoord (snd _ _).affCoord)
  hom_inv_id := by
    refine affSpace_ext ?_
    rintro (i|j)
    · rw [affCoord_comp, affCoord_toAffSpace, Sum.elim_inl,
          ← affCoord_comp, pair_fst, affCoord_reindex, affCoord_id]
    · rw [affCoord_comp, affCoord_toAffSpace, Sum.elim_inr,
          ← affCoord_comp, pair_snd, affCoord_reindex, affCoord_id]
  inv_hom_id := by
    apply prod_ext
    · rw [Category.assoc, pair_fst, Category.id_comp]
      apply affSpace_ext
      intro i
      rw [affCoord_comp_reindex, affCoord_toAffSpace, Sum.elim_inl]
    · rw [Category.assoc, pair_snd, Category.id_comp]
      apply affSpace_ext
      intro i
      rw [affCoord_comp_reindex, affCoord_toAffSpace, Sum.elim_inr]

@[reassoc (attr := simp)] lemma affSpaceSumIso_hom_fst :
    (affSpaceSumIso n m S).hom ≫ fst _ _ = affReindex Sum.inl _ :=
  pair_fst ..

@[reassoc (attr := simp)] lemma affSpaceSumIso_hom_snd :
    (affSpaceSumIso n m S).hom ≫ snd _ _ = affReindex Sum.inr _ :=
  pair_snd ..

@[reassoc (attr := simp)] lemma affSpaceSumIso_inv_fst :
    (affSpaceSumIso n m S).inv ≫ affReindex Sum.inl _ = fst _ _ := by
  rw [← affSpaceSumIso_hom_fst, Iso.inv_hom_id_assoc]

@[reassoc (attr := simp)] lemma affSpaceSumIso_inv_snd :
    (affSpaceSumIso n m S).inv ≫ affReindex Sum.inr _ = snd _ _ := by
  rw [← affSpaceSumIso_hom_snd, Iso.inv_hom_id_assoc]

end AlgebraicGeometry.SFT
