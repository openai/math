module

public import OAI.NumberTheory.Langlands.CompactBasic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Lie algebras of matrix groups: foundational definitions

For locally compact groups admitting a topological embedding into
some `GL(n, ℂ)`, we use the real Lie algebra `LieAlg`, modeled (up to
isomorphism) as a Lie subalgebra of the matrix algebra via restriction
of the exponential map. We include an inner product, invariant for compact
groups.

For convenience these operations are total; expect their laws only under
`[IsMatrixLie G]`. A later file deduces this from `[IsCompactLie G]`.
-/

open Filter Topology Matrix
open scoped Matrix.Norms.Frobenius

noncomputable section

namespace OAI.NumberTheory.Langlands

@[expose] public section

/-- Matrix group. Here this means locally compact and admitting a topological
embedding into some `GL(n, ℂ)`. Redundant hypotheses included for convenience. -/
class IsMatrixLie (G : Type*) [Group G] [TopologicalSpace G] : Prop extends
    IsTopologicalGroup G, LocallyCompactSpace G, IsLie G, T2Space G,
    SecondCountableTopology G where
  embedding : ∃ (n : ℕ) (ρ : G →* Matrix (Fin n) (Fin n) ℂ), IsEmbedding ρ

attribute [instance 70]
  IsMatrixLie.toIsTopologicalGroup IsMatrixLie.toLocallyCompactSpace
  IsMatrixLie.toIsLie IsMatrixLie.toT2Space IsMatrixLie.toSecondCountableTopology

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]

namespace MatLie

variable (G) in
/-- An embedding as a matrix group. -/
structure Emb where
  n : ℕ
  ρ : G →* Matrix (Fin n) (Fin n) ℂ
  embedding : IsEmbedding ρ

abbrev Emb.Mat (S : Emb G) := Matrix (Fin S.n) (Fin S.n) ℂ

def Emb.Flows (S : Emb G) (x : S.Mat) : Prop :=
  ∀ t : ℝ, NormedSpace.exp (t • x) ∈ Set.range S.ρ

def Emb.Unitary (S : Emb G) : Prop :=
  ∀ g, S.ρ g ∈ unitary S.Mat

/-- Internal data type for the chosen Lie algebra, hiding implementation choices. -/
structure Model (G : Type*) where
  V : Type
  [normed : NormedAddCommGroup V]
  [inner : InnerProductSpace ℝ V]
  [finite : FiniteDimensional ℝ V]
  [bracket : Bracket V V]
  add_lie : ∀ x y z : V, ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆
  lie_add : ∀ x y z : V, ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆
  lie_self : ∀ x : V, ⁅x, x⁆ = 0
  leibniz_lie : ∀ x y z : V, ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆
  lie_smul : ∀ (t : ℝ) (x y : V), ⁅x, t • y⁆ = t • ⁅x, y⁆
  exp : V → G

attribute [instance] Model.normed Model.inner Model.finite

instance {G : Type*} (A : Model G) : LieRing A.V where
  toBracket := A.bracket
  add_lie := A.add_lie
  lie_add := A.lie_add
  lie_self := A.lie_self
  leibniz_lie := A.leibniz_lie

instance {G : Type*} (A : Model G) : LieAlgebra ℝ A.V where
  lie_smul := A.lie_smul

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Realization of a Lie algebra in matrices. -/
structure Realization {V : Type*} [LieRing V] [LieAlgebra ℝ V] (exp : V → G)
    extends Emb G where
  d : V →ₗ⁅ℝ⁆ toEmb.Mat
  inj : Function.Injective d
  surj : ∀ {x}, toEmb.Flows x → x ∈ Set.range d
  exp_eq (x) : ρ (exp x) = NormedSpace.exp (d x)

def Model.Good (A : Model G) : Prop :=
  ∃ R : Realization A.exp, (∀ x, ‖R.d x‖ = ‖x‖) ∧
    ((∃ S : Emb G, S.Unitary) → R.toEmb.Unitary)

variable (G)

local instance : Nonempty (Model G) := ⟨
  { V := ℝ
    add_lie := add_lie
    lie_add := lie_add
    lie_self := lie_self
    leibniz_lie := leibniz_lie
    lie_smul := lie_smul
    exp := fun _ ↦ 1 }⟩

@[no_expose] def chosen : Model G := Classical.epsilon Model.Good

lemma chosen_good (h : ∃ A : Model G, A.Good) : (chosen G).Good :=
  Classical.epsilon_spec h

end MatLie

open MatLie

/-- Lie algebra of a matrix group, over the reals. -/
def LieAlg (G : Type*) [Group G] [TopologicalSpace G] : Type := (chosen G).V

namespace LieAlg

instance : NormedAddCommGroup (LieAlg G) := (chosen G).normed
instance : InnerProductSpace ℝ (LieAlg G) := (chosen G).inner
instance : FiniteDimensional ℝ (LieAlg G) := (chosen G).finite
instance : LieRing (LieAlg G) := inferInstanceAs (LieRing (chosen G).V)
instance : LieAlgebra ℝ (LieAlg G) := inferInstanceAs (LieAlgebra ℝ (chosen G).V)

instance : MeasurableSpace (LieAlg G) := borel _
instance : BorelSpace (LieAlg G) := ⟨rfl⟩

/-- Exponential. -/
def exp : LieAlg G → G := (chosen G).exp

/-- Inverse to exp on small elements (unspecified elsewhere). -/
def log : G → LieAlg G := Classical.epsilon fun f ↦
  Tendsto f (𝓝 1) (𝓝 0) ∧ (∀ᶠ g in 𝓝 1, exp (f g) = g) ∧ (∀ᶠ X in 𝓝 0, f (exp X) = X)

/-- Differential of a continuous homomorphism of matrix Lie groups. -/
def map (f : G →ₜ* H) : LieAlg G →ₗ⁅ℝ⁆ LieAlg H :=
  Classical.epsilon fun d ↦ ∀ X, exp (d X) = f (exp X)

/-- Adjoint action. -/
def Ad (g : G) : LieAlg G ≃ₗ⁅ℝ⁆ LieAlg G :=
  have : Nonempty (LieAlg G ≃ₗ⁅ℝ⁆ LieAlg G) := ⟨LieEquiv.refl⟩
  Classical.epsilon fun d ↦ ∀ X, exp (d X) = g * exp X * g⁻¹

end LieAlg

end

end OAI.NumberTheory.Langlands
