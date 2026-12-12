module

public import OAI.NumberTheory.Transcendence.Geo.Affine.CellCover

/-!
# Weak skeletons

Assembly specs. Extend the old library's `TopAffine` cell skeleton
lemmas. The conclusion `Weak` has a lower as well as an upper control.
This is useful for (co)homological presentations that have to lift
along actual maps, as opposed to working up to subquotients.

We use a variant of the Basic Lemma / cellular filtration method for
Nori motives (cf. PeriodRelations Paper 6 and references therein). On affine
cells, the low-degree control is achieved using low-degree weak Lefschetz
for possibly singular affines with prescribed (proper-dimensional)
loci. For that, use resolution and smooth weak Lefschetz with SNC
boundary. In the other direction, to kill higher cohomology, one might
use affine vanishing for singular affines. We instead use a de Rham
argument as in old `TopAffine`. Indeed, one can compute the map induced
by such a skeleton by mapping on to a smooth affine resolution, because
we only need to lift from a source computing cohomology in sufficiently
low degrees. Thinness between smooth affine cells forces the requisite
vanishing, essentially because high-degree global forms die.
-/

@[expose] public section
open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Skeleton

open Cell

local notation "pull'[" s "]" => Cell.pullS (SFT.anFunctor (Sp.pt s)) ℚ

/-- Dimension bound on the points of a support (`Order.height` using
the specialization order convention of this library; transcendence
degree for schemes of finite type over a field). Only used on
constructible sets. -/
def Low {X : Scheme.{0}} (t : Set X) (n : ℤ) : Prop :=
  ∀ x ∈ t, 0 ≤ n ∧ Order.height x ≤ (n.toNat : ℕ∞)

/-- Thin maps kill pullback on cell cohomology. As in old
`TopAffine.ThinPull`, over more general fields (so change dimension to
relative dimension). -/
def ThinPull : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (s : K →+* ℂ) (n : ℤ)
    {D A : Cell (SchFT K)} (f : D ⟶ A),
    (∀ i, Smooth (D.X i).π) → (∀ i, IsAffine (D.X i).X) →
    (∀ i, Smooth (A.X i).π) → (∀ i, IsAffine (A.X i).X) →
    (∀ i j, ∃ (B : SchFT K) (u : D.X i ⟶ℤ B) (v : B ⟶ A.X j),
      f.f i j = ZArrow.comp u (FreeAbelianGroup.of v) ∧
      Low (Set.range v.hom) (n - A.deg j - 1)) →
    pull'[s] n f = 0

/-- Any cell admits a smooth weak skeleton: detects cohomology in
degree n, is bijective below, zero above (simultaneously for all
embeddings). -/
def Weak : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (Z : Cell (SchFT K)) (n : ℤ),
    ∃ (X : Cell (SchFT K)) (f : X ⟶ Z),
      (∀ i, Smooth (X.X i).π) ∧ (∀ i, IsAffine (X.X i).X) ∧
      ∀ s : K →+* ℂ,
        Function.Injective (pull'[s] n f) ∧
        (∀ m < n, Function.Bijective (pull'[s] m f)) ∧
        (∀ m > n, pull'[s] m f = 0)

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Skeleton
