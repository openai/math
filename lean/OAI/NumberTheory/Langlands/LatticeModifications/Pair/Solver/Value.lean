module

public import Mathlib.Analysis.Complex.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cadence

/-!
# Solver: what an Exchange pairing value means

The question (MS4 `contraction`:664) is whether our value is for
an authentic pairing of probes. The session-level guarantee: compute
it on probe charges with one-sided programs and a double quotient
(`pairing`:604), then extend by bilinearity.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Solver

open Filter Topology Cadence

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S] [TensorMeasured S]
  {b c : Base S} {s t : Format} {x : Station b s} {y : Station c t}

/-- At a given session: the double quotient length with speaking programs
tends to the stated value on powered probes (hence, this computes on the
complex spans of those probes too). -/
structure Value (g : Session x y) (Q : Batteries S)
    (B : (b.cat → ℂ) →ₗ[ℂ] (c.cat → ℂ) →ₗ[ℂ] ℂ) : Prop where
  good : g.Good
  enough : Q.Enough
  left (χ) : Powered g.bank x χ →
    ∃ p, ∀ U : UFrame ℕ, U.f ≤ atTop → Speaks U g Q χ p
  right (ψ) : Powered g.bank y ψ →
    ∃ q, ∀ U : UFrame ℕ, U.f ≤ atTop → Speaks U g.swap Q ψ q
  tends {χ ψ p q} {U : UFrame ℕ} :
    U.f ≤ atTop → Powered g.bank x χ → Powered g.bank y ψ →
    Speaks U g Q χ p → Speaks U g.swap Q ψ q →
    Tendsto (fun n => Complex.ofReal (p.read q (len S) (g.pad n).box))
      atTop (𝓝 (B (fun i => χ i) (fun j => ψ j)))

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Solver
