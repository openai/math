module

public import OAI.NumberTheory.Langlands.AG.DimAPI
public import OAI.NumberTheory.Langlands.AG.ChowLocalDegree
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground

/-!
# Local finite horizontal model for isolated projections

An ingredient for curve lifting.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open Wall AG Space _root_.CategoryTheory

variable {G : Ground} {ι : Type}

/-- Local horizontal finite model of an affine projection. The base ring A is
a polynomial ring; r gives the localization on the original ring; this function
corresponds to h from the finite subalgebra in the localization. -/
structure Spray (G : Ground) {A R : Type} [CommRing A] [Algebra G.k A]
    [CommRing R] [Algebra G.k R] (f : A →ₐ[G.k] R) where
  r : R
  C : CommAlgCat.{0} G.k
  g : A →ₐ[G.k] C
  h : C
  map : C →ₐ[G.k] Localization.Away r
  over (a : A) : map (g a) = algebraMap _ _ (f a)
  eqn : map h = algebraMap _ _ r
  inj : Function.Injective map
  finite : g.toRingHom.Finite
  horizontal {a : A} (ha : a ≠ 0) (c : C) : g a * c = 0 → c = 0
  powers (y : Localization.Away r) : ∃ (e n : ℕ) (c : C), y ^ (G.p ^ e) * map h ^ n = map c

class SprayAPI (G : Ground) : Prop where
  exists_spray {ι : Type} [Finite ι] {R : CommAlgCat.{0} G.k}
      (hp : PerfectQP (Spec R)) {f : MvPolynomial ι G.k →ₐ[G.k] R}
      {x : pt G.k ⟶ Spec R}
      (hi : IsolatedAt (Spec.map (CommAlgCat.ofHom f)) x)
      (pure : ∀ a, IsMin a → a ⤳ bpt x → HasDim a (Nat.card ι)) :
    ∃ s : Spray G f, (show R ⟶ baseAlg G.k from x.app ()).hom s.r ≠ 0

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
