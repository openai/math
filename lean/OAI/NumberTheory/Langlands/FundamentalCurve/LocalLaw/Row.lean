module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Centroid
public import OAI.NumberTheory.Langlands.FourierDefs

/-!
# Row matrices

We use the coefficient `∫ f(g)ρ(g)` (positive argument). For an invariant
kernel `k(x,y)` this is applied to `f(x)=k(x,1)`. Also a two-variable
extraction functional.

Small API to break up transitive dependencies: the `RowPW` assumption
packages some basic results on compact groups.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open Set Filter Topology
open scoped Analysis.Langlands.Frobenius

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- Matrix average of the representation. -/
def matrix (X : UDual G) (m : Mean G) : X.Mat :=
  m.cen X.ρ

/-- Row coefficient. -/
def row (X : UDual G) (f : G → ℝ) : X.Mat :=
  (Haar G).cen fun x => f x • X.ρ x

variable (G) in
/-- Group-pair law used in extraction. `p.1` first argument, `p.2` second;
integrate first argument first. -/
def haarPair : Mean (G × G) :=
  ((Haar G).prod (Haar G)).map Prod.swap continuous_swap

/-- Matrix-valued extractor. -/
def extract (X : UDual G) (M : X.Mat) (k : G → G → ℝ) : X.Mat :=
  (haarPair G).cen fun p => k p.1 p.2 • (X.ρ p.1 * M * X.ρ p.2⁻¹)

/-- Normalized trace. -/
def tr (X : UDual G) : X.Mat →ₗ[ℂ] ℂ :=
  (X.dim : ℂ)⁻¹ • Matrix.traceLinearMap _ ℂ ℂ

variable (G) in
class RowPW : Prop where
  pos (X : UDual G) : 0 < X.dim
  schur (X : UDual G) (M : X.Mat) (h : ∀ g, M * X.ρ g = X.ρ g * M) :
    ∃ c : ℂ, M = c • 1
  ext {f g : G → ℝ} : Continuous f → Continuous g →
    (∀ X, row X f = row X g) → f = g

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
