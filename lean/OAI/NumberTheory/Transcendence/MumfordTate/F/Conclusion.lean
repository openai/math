module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.InputDefs


@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.F

open Filter Groups Matrix Arith.Local

/-- Conclusion of the trace theorem for a geometric space, for every
C in the statement. This does *not* hypothesize that C commutes with
Hodge, respects comparison maps, etc.: `X.group` in application is indeed
Π (per Theorem G). -/
def TraceConclusion {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]
    (X : Sys K n) (φ : Phi) : Prop :=
  ∃ S : Finset Nat.Primes, ∀ C : Matrix n n ℂ, IsRationalPoint ℚ C →
    (∀ g ∈ X.group, C * g.val = g.val * C) →
    IsRationalPoint K (X.dR X C) ∧
    ∀ p ∉ S, ∀ ι : qbar →+* PadicAlgCl p,
      ∃ r : ℚ, ∀ κ : qbar →+* PadicAlgCl p, SamePlace K ι κ →
        (X.dR X C * (X.cr φ p κ).val).trace = r ∧
        ∀ ℓ, ℓ ≠ p → ∀ σ, IsGeoFrobK K κ σ → (C * (X.rho ℓ σ).val).trace = r

/-- Full generality; eventual application specializes to concrete geo, φ. -/
def TraceTheoremFor (geo : GeoPred) (φ : Phi) : Prop :=
  AllSys geo (fun _ _ _ _ _ X => TraceConclusion X φ)

end OAI.NumberTheory.Transcendence.MumfordTate.F
