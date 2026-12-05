module

public import OAI.Yamabe.Gauge.PairQuasiIsomorphism
public import OAI.Yamabe.Degree.GaugeDegree

namespace OAI

@[expose] public noncomputable section

open Set Filter
open scoped Topology ContDiff
namespace Yamabe.Degree
open Yamabe.Gauge Yamabe.Manifolds

variable {G H X Y X' Y' : Type}
    [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']

variable (a : AffineAction G X) (b : SmoothRepresentation G Y) (f : X → Y) (K : Set X)
    (a' : AffineAction H X') (b' : SmoothRepresentation H Y') (f' : X' → Y') (K' : Set X')
    (ρ : G →G H) (F : X → X') (A : X → Y →L[ℝ] Y') (d : ℕ)

/-- The set of gauge orbits in `K` mapping to a given orbit. -/
def sheets (y : X') : Set a.OrbitSpace :=
    a.orbitProjection '' {x ∈ K | a'.orbitProjection (F x) = a'.orbitProjection y}

def Covers : Prop :=
  ∀ y ∈ K', (sheets a K a' F y).Finite ∧ (sheets a K a' F y).ncard = d

/-- A covering germ of oriented Fredholm problems except for orientation data.
The maps need not be isomorphisms away from kernels/cokernels. -/
structure Transfer : Prop where
  equiv : ∀ g x, F (a.act g x) = a'.act (ρ g) (F x)
  equiv_op : ∀ g x v, A (a.act g x) (b.lin g v) = b'.lin (ρ g) (A x v)
  smooth : ∀ x ∈ K, ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ F z
  smooth_op : ∀ x ∈ K, ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ A z
  comm : ∀ x ∈ K, ∀ᶠ z in 𝓝 x, f' (F z) = A z (f z)
  quasi : ∀ x ∈ K,
    OperatorPair.QuasiIso (linearization a f x) (linearization a' f' (F x)) (fderiv ℝ F x) (A x)
  maps : MapsTo F K K'
  covers : Covers a K a' K' F d

def Matches (o : OrientationField a f) (o' : OrientationField a' f') : Prop :=
  ∀ x ∈ K,
    OperatorPair.quasiTransport (linearization a f x) (linearization a' f' (F x)) (fderiv ℝ F x) (A x) (o x) = o' (F x)

variable {a K a' K' F}

omit [LieGroup G] [LieGroup H] [CompleteSpace X] [CompleteSpace X'] in
theorem covers_one
    (hinj : ∀ x ∈ K, ∀ z ∈ K, a'.orbitProjection (F x) = a'.orbitProjection (F z) → a.orbitProjection x = a.orbitProjection z)
    (hsurj : ∀ y ∈ K', ∃ x ∈ K, a'.orbitProjection (F x) = a'.orbitProjection y) :
    Covers a K a' K' F 1 := by
  intro y hy
  obtain ⟨x,hx,e⟩ := hsurj y hy
  have : sheets a K a' F y = {a.orbitProjection x} := by
    ext q
    constructor
    · rintro ⟨z,⟨hz,w⟩,rfl⟩
      exact hinj _ hz x hx (w.trans e.symm)
    · rintro rfl
      exact ⟨x,⟨hx,e⟩,rfl⟩
  rw [this]
  exact ⟨finite_singleton _, ncard_singleton _⟩

end Yamabe.Degree

end

end OAI
