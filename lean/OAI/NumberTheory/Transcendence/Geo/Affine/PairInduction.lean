module

public import OAI.NumberTheory.Transcendence.Geo.An.Arrow
public import OAI.NumberTheory.Transcendence.Geo.Betti.PullH
public import OAI.NumberTheory.Transcendence.Geo.Point.ProdProperty
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Gm

/-! # Induction for the quiver of pairs

Spec (`PairInduction`), shared between

* reduction of Nori objects to top affine cohomology;
* comparison with the standard quiver definition of Nori motives.

A vertex is a closed pair equipped with a degree and a formal twist.
Arrows correspond to pullback, triple connecting maps and stabilization
(product with a generator for Gm, both degree and twist go up by one).
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.TopAffine

open Betti

/-- A closed pair, degree, and twist. -/
structure PairVertex (K : Type) [Field K] where
  X : SchFT K
  Y : SchFT K
  i : Y ⟶ X
  [closed : IsClosedImmersion i.hom]
  n : ℤ
  t : ℤ

namespace PairVertex

attribute [instance] closed

variable {K : Type} [Field K] (s : K →+* ℂ) (F : Type) [Field F]
  {X Y : SchFT K}

abbrev of (i : Y ⟶ X) [IsClosedImmersion i.hom] (n t : ℤ) : PairVertex K :=
  ⟨X, Y, i, n, t⟩

/-- Relative Betti cohomology at a vertex. -/
abbrev H (V : PairVertex K) := relCohom F (V.i.an (Sp.pt s)) V.n

abbrev stab (V : PairVertex K) : PairVertex K :=
  of (SFT.prodMap V.i (𝟙 (Gm K))) (V.n+1) (V.t+1)

abbrev fstPull (V : PairVertex K) :=
  relPullH F _ _ _ _ (SFT.an_comm (Sp.pt s) (SFT.prodMap_fst V.i (𝟙 (Gm K)))) (V.n+1)

/-- Stabilization, axiomatized by the only property needed in the induction. -/
structure Stabilization where
  map (V : PairVertex K) : V.H s F →ₗ[F] V.stab.H s F
  independent (V : PairVertex K) (x : V.H s F) (y : relCohom F (V.i.an (Sp.pt s)) (V.n+1)) :
    map V x = V.fstPull s F y → x = 0

variable {s F}

/-- Arrows of the stable pair quiver. -/
inductive Arrow (st : Stabilization s F) :
    (V W : PairVertex K) → (V.H s F →ₗ[F] W.H s F) → Prop where
  | pull {X Y X' Y' : SchFT K}
    (i : Y ⟶ X) [IsClosedImmersion i.hom] (i' : Y' ⟶ X') [IsClosedImmersion i'.hom]
    (f : X' ⟶ X) (g : Y' ⟶ Y) (w : i' ≫ f = g ≫ i) (n t : ℤ) :
    Arrow st (of i n t) (of i' n t)
      (relPullH F _ _ _ _ (SFT.an_comm (Sp.pt s) w) n)
  | triple {X Y Z : SchFT K}
    (j : Z ⟶ Y) [IsClosedImmersion j.hom] (i : Y ⟶ X) [IsClosedImmersion i.hom] (n t : ℤ) :
    Arrow st (of j n t) (of i (n+1) t)
      (δH F (i.an (Sp.pt s)) rfl ∘ₗ πH F (j.an (Sp.pt s)) n)
  | stabilize (V : PairVertex K) :
    Arrow st V V.stab (st.map V)

/-- Property closed under passing to a subquotient via a short zigzag.

Concretely, suppose we have
```
     f      g      h
  V ---> A <--- B ---> W
```
and the linear relation defined by this zigzag is surjective onto V
and injects into W. Then if W has the property, so does V. -/
def Propagates (st : Stabilization s F) (P : PairVertex K → Prop) : Prop :=
  ∀ {V A B W : PairVertex K} {f g h},
    Arrow st V A f → Arrow st B A g → Arrow st B W h →
    (∀ x, ∃ y, f x = g y) →
    (∀ x y, f x = g y → h y = 0 → x = 0) →
    P W → P V

/-- Smooth connected affine, empty boundary. -/
def Basic (s : K →+* ℂ) (V : PairVertex K) : Prop :=
  Smooth V.X.π ∧ PathConnectedSpace (V.X.pt (Sp.pt s)) ∧ IsAffine V.X.X ∧ IsEmpty V.Y.X

end PairVertex

open PairVertex

/-- A property of pair vertices which propagates and holds on basic vertices
holds everywhere. -/
def PairInduction : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] {s : K →+* ℂ} {F : Type} [Field F]
    (st : Stabilization s F) (P : PairVertex K → Prop),
    Propagates st P → (∀ V, Basic s V → P V) → ∀ V, P V

/-- In particular, quiver endomorphisms are determined on basic vertices. -/
lemma PairInduction.op_zero (h : PairInduction)
    {K : Type} [Field K] [CharZero K] {s : K →+* ℂ} {F : Type} [Field F]
    (st : Stabilization s F)
    (u : ∀ V : PairVertex K, V.H s F →ₗ[F] V.H s F)
    (hu : ∀ V W f, Arrow st V W f → ∀ x, f (u V x) = u W (f x))
    (hb : ∀ V, Basic s V → u V = 0) : ∀ V, u V = 0 := by
  refine h st (fun V => u V = 0) ?_ hb
  intro V A B W f g k hf hg hk hs hi hw
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, he⟩ := hs x
  apply hi _ (u B y)
  · rw [hu _ _ _ hf, hu _ _ _ hg, he]
  · rw [hu _ _ _ hk, hw, LinearMap.zero_apply]

end OAI.NumberTheory.Transcendence.TopAffine
