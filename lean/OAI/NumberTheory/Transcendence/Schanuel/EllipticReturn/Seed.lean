module

public import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Quadrilateral
public import OAI.NumberTheory.Transcendence.Schanuel.Return.Orbits
public import OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Basic

/-!
# The elliptic seed return lemma

The pair of activations fits the elliptic return quadrilaterals, in
macro distance at both full width and a high band. This uses a mesh
regime with digit scale N = o(k·√log k), in addition to k = o(N)
already in DigitScale.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn

open Return Filter
open scoped Topology

/-- Compatibility with elliptic return quadrilaterals. -/
def SeedReturn : Prop :=
  ∀ {ι : Type} [StateSpace.Facts] (M : DigitScale ι),
    Tendsto (fun i => (M.N i : ℝ) / (M.k i * √(M.r i))) M.U (𝓝 0) →
    ∀ {L : ι → ℕ}, L ≤ M.N → (∀ᶠ i in M.U, M.k i ≤ 2 ^ L i) →
    ∀ W : ScalarTest M,
      Fits M.U (Eligible M (L + M.N) (Register.pair (W.fullTest false) (W.fullTest true)))
