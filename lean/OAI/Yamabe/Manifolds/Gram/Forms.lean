module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace OAI

/-!
# Fiberwise metric algebra: definitions

We use unbundled fields of `Gram`s (curried continuous bilinear maps), with
a separate positivity predicate, to describe (Euclidean) metrics on fibers.
Operations are total, without finite-dimensionality or positivity
arguments; their mathematical properties can require both.
-/

@[expose] public section

noncomputable section
namespace Yamabe.Manifolds

open ContinuousLinearMap

/-- Candidate Euclidean metric on a single fiber. -/
abbrev Gram (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] ℝ

/-- Standard metric in an inner product space. -/
def Gram.std (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Gram E :=
  innerSL ℝ

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Positive-definiteness and symmetry. -/
structure IsGram (g : Gram E) : Prop where
  symm (x y : E) : g x y = g y x
  pos {x : E} : x ≠ 0 → 0 < g x x

/-- Invertible isometry; does not assume positivity. -/
structure IsGramIso (g : Gram E) (h : Gram F) (A : E →L[ℝ] F) : Prop where
  isInvertible : A.IsInvertible
  map (x y : E) : h (A x) (A y) = g x y

namespace Gram

/-- Pullback form. -/
def pull (A : E →L[ℝ] F) (h : Gram F) : Gram E :=
  h.bilinearComp A A

/-- Length. -/
def length (g : Gram E) (x : E) : ℝ :=
  Real.sqrt (g x x)

/-- Orthogonal product. -/
def cross (g : Gram E) (h : Gram F) : Gram (E × F) :=
  g.pull (fst ℝ E F) + h.pull (snd ℝ E F)

/-- Metric adjoint of linear maps. -/
@[irreducible] def adj (g : Gram E) (h : Gram F) : (E →L[ℝ] F) →L[ℝ] F →L[ℝ] E :=
  (compL ℝ F _ E g.inverse) ∘L (h.precompR E).flip

open Classical in
/-- Metric trace (contracts both arguments). -/
@[irreducible] def trace (g : Gram E) : (E →L[ℝ] E →L[ℝ] F) →L[ℝ] F :=
  if _ : FiniteDimensional ℝ E then
    let b := Module.finBasis ℝ E
    ∑ i, (apply ℝ F (g.inverse (b.coord i).toContinuousLinearMap)) ∘L
      (apply ℝ _ (b i))
  else 0

/-- Hilbert-Schmidt metric. -/
@[irreducible] def hom (g : Gram E) (h : Gram F) : Gram (E →L[ℝ] F) :=
  (compL ℝ _ _ ℝ g.trace) ∘L (h.precompR E).precompL E

/-- Dual metric. -/
def dual (g : Gram E) : Gram (E →L[ℝ] ℝ) :=
  g.hom (std ℝ)

/-- Positive isometry taking `g` to `h`. -/
@[irreducible] def transport (g h : Gram E) : E →L[ℝ] E :=
  Classical.epsilon fun A =>
    IsGramIso g h A ∧ IsGram (h ∘L A)

end Gram

end Yamabe.Manifolds

end

end

end OAI
