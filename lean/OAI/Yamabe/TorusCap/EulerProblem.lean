module

public import OAI.Yamabe.TorusCap.EulerComparisonSplit
public import OAI.Yamabe.Gauge.AffineAction
public import OAI.Yamabe.Manifolds.Lie.Adjoint
public import Mathlib.Topology.Connected.PathConnected

namespace OAI

/-!
# Euler number data

Suppose `η : H → G` is a closed embedding of Lie groups, with
finite-dimensional compact quotient `H\G`. A representation `σ`
of H on V gives an associated vector bundle over `H\G`.

This file defines the Euler data used to relate a pair of counts:
a flag problem with an additional row with values in V, and
the unflagged problem. We use **relative orientations** of the
base `H\G` and the vector bundle. These follow from identifying
Lie(G)/Lie(H) with V as real vector spaces in such a way that
the two H-actions there are elementwise orientation-compatible.

The Euler number we need will always come equipped with a
*certificate*: an explicit section, transverse to zero, and with
a list of its zeros, each with positive relative orientation.
-/

set_option autoImplicit false

@[expose] public section

open Topology

namespace Yamabe.TorusCap

open Yamabe.Manifolds Yamabe.Gauge

variable {G H : Type}
    [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    [Group H] [TopologicalSpace H] [Space H] [LieGroup H]

/-- Lie(H) embeds in Lie(G) with quotient V. -/
structure FlagSplit (η : H →G G) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  embed : IsClosedEmbedding η
  p : Lie G →L[ℝ] V
  split : SplitQuot η.dLie p

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Data certifying Euler number N (for V finite dimensional). -/
structure EulerProblem (η : H →G G) (σ : SmoothRepresentation H V) (N : ℕ) extends FlagSplit η V where
  /-- The quotient is compact. -/
  cocompact : ∃ K : Set G, IsCompact K ∧ ∀ g : G, ∃ h : H, ∃ k ∈ K, g = η h * k
  /-- Every component of G comes from H. -/
  components (g : G) : ∃ h : H, Joined g (η h)
  /-- The adjoint/representation actions have the same determinant sign. -/
  sign (h : H) : ∃ u : V ≃L[ℝ] V, Joined (σ.lin h) u ∧
    ∀ ξ : Lie G, p (Lie.Ad G (η h) ξ) = u (p ξ)
  /-- A section. -/
  s : G → V
  sm : Smooth ⊤ s
  equiv (h : H) (g : G) : s (η h * g) = σ.lin h (s g)
  root : Fin N → G
  roots (g : G) : s g = 0 ↔ ∃ j h, g = η h * root j
  unique (i j : Fin N) (h : H) : root i = η h * root j → i = j
  /-- Root derivative: nonsingular, preserving orientation. -/
  ds (j : Fin N) : ∃ u : V ≃L[ℝ] V, Joined 1 u ∧
    ∀ ξ : Lie G,
      fderiv ℝ (fun v => s (Lie.exp G v * root j)) 0 ξ = u (p ξ)

end Yamabe.TorusCap

end

end OAI
