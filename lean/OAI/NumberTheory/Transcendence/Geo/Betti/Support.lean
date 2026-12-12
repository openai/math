module

public import OAI.NumberTheory.Transcendence.Geo.Betti.ExciseCup
public import OAI.NumberTheory.Transcendence.Geo.Betti.Spaces

/-!
# Cup product on relative cohomology by an ordinary class near support

For a pair (X,D) and class on an open U containing the complement of D.
When D is itself open, ordinary excision suffices to define the product
(`NearSupp.cup`). In general, use that a relative class can be lifted by
thickening D to an open neighborhood.

This file: key definitions; see SupportAPI for properties.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace OAI.NumberTheory.Transcendence.Betti

variable {X D U : Type} [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace U]
  {i k l : ℤ}

/-- Hypotheses for cohomology action on H(X,D) by H(U).
The images must cover X, but needn't be disjoint. -/
structure SupportPair (b : C(D, X)) (j : C(U, X)) : Prop where
  regular : BettiRegular X
  regular_bd : BettiRegular D
  embedding : IsEmbedding b
  openEmbedding : IsOpenEmbedding j
  cover : (range b)ᶜ ⊆ range j

variable (b : C(D, X)) {W : Set X}

def toSub (h : range b ⊆ W) : C(D, W) :=
  ⟨fun d => ⟨b d,h (mem_range_self d)⟩, b.continuous.subtype_mk _⟩

/-- Forget supports. -/
def fromSub (R : Type) [Ring R] (b : C(D, X)) (h : range b ⊆ W) (i : ℤ) :
    subH R W i →ₗ[R] relCohom R b i :=
  relPullH R b (subVal W) (.id X) (toSub b h) rfl i

variable {R : Type} [CommRing R] (h : i+k=l)

/-- Characterization by lifting the relative class to a neighborhood. -/
def IsSupportCup (b : C(D, X)) (j : C(U, X)) (h : i+k=l)
    (p : cohom R U i →ₗ[R] relCohom R b k →ₗ[R] relCohom R b l) : Prop :=
  ∀ {W : Set X} (g : range b ⊆ W) (hw : NearSupp W j)
    (x : cohom R U i) (y : subH R W k),
    p x (fromSub R b g k y) = fromSub R b g l (hw.cup h x y)

/-- Cup product. -/
def supportCup (b : C(D, X)) (j : C(U, X)) (h : i+k=l) :
    cohom R U i →ₗ[R] relCohom R b k →ₗ[R] relCohom R b l :=
  @Classical.epsilon _ ⟨0⟩ (IsSupportCup b j h)

end OAI.NumberTheory.Transcendence.Betti
