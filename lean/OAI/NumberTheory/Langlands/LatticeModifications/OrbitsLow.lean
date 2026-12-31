module

public import OAI.NumberTheory.Langlands.LatticeModifications.BranchGeometry
public import OAI.NumberTheory.Langlands.LatticeModifications.AtlasStandard
public import OAI.NumberTheory.Langlands.LatticeModifications.AtlasMotion
public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsNeutral
public import OAI.NumberTheory.Langlands.LatticeModifications.JetDim
public import OAI.NumberTheory.Langlands.AG.DimensionDefs

/-! # Lower bound for orbits -/

@[expose] public section

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space


variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {σ : E ≃ E} {w : List (Step n E)}

namespace uAtlas

def neighbors {A : CommAlgCat.{0} k} {l u : ℕ∞} (hu : Room w l u)
    (x : std p k σ w l A) : Set (std p k σ w l A) :=
  {y | ∃ j e, move hu j x.val.1 e = y.val.1}

def orbitSize {l u : ℕ∞} (hu : Room w l u) (x : std p k σ w l (CommAlgCat.of k k))
    (P : PrimeSpectrum (CommAlgCat.of k k)) : WithBot ℕ∞ :=
  dimSet (closure ((fun y => point y P) '' neighbors hu x))

variable (p k σ w)

structure Low (l : ℕ) : Prop where
  bound {u : ℕ∞} (hu : Room w l u)
      (x : std p k σ w l (CommAlgCat.of k k)) (P) :
    (jetDim n E l : WithBot ℕ∞) ≤ orbitSize hu x P
  strict (hw : Neutral σ w) {u : ℕ∞} (hu : Room w l u)
      (x : std p k σ w l (CommAlgCat.of k k)) (P) :
    point x.val.1 P ∉ basic p k σ w l →
    (jetDim n E l : WithBot ℕ∞) < orbitSize hu x P
  gap (hw : Neutral σ w) {u : ℕ∞} (hu : Room w l u)
      (x : std p k σ w l (CommAlgCat.of k k)) (P) :
    point x.val.1 P ∉ basic p k σ w l →
    (jetDim n E l : WithBot ℕ∞) + n ≤ orbitSize hu x P
  large (hw : Neutral σ w) {u : ℕ∞} (hu : Room w l u)
      (x : std p k σ w l (CommAlgCat.of k k)) (P) :
    point x.val.1 P ∉ basic p k σ w l → 2 ≤ n

end uAtlas

variable (p k n E)

class OrbitLow : Prop where
  eventually (σ : E ≃ E) (w : List (Step n E)) :
    ∃ l₀, ∀ l ≥ l₀, uAtlas.Low p k σ w l

end OAI.NumberTheory.Langlands.LatticeModifications
