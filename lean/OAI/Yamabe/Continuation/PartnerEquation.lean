module

public import OAI.Yamabe.Continuation.FixedDegree
public import OAI.Yamabe.Continuation.RegularLayers

namespace OAI

/-!
# Isolating the fixed stratum

A `EquationLayer` is meant to describe a stratum of the configuration space over one
bundle. When stabilizers occur outside the stratum, we construct an auxiliary
layer (`FixedStratum`) describing the complementary stratum of non-free points.
-/

@[expose] public section

namespace Yamabe.Continuation.PerturbedEquations
open Manifolds StratumInduction.Lifting Topology

variable {I : Type}

/-- A second layer describing the stratum left over inside a larger open set. -/
structure FixedStratum (l : EquationLayer I) (Utri : Set l.X) where
  layer : EquationLayer I
  regular_equation : layer.RegularEquation
  negative_index : layer.index < 0
  map : layer.Configuration → l.a.OrbitSpace
  embedding : IsEmbedding map
  image : Set.range map = l.a.orbitProjection '' (Utri \ l.U)
  solution : ∀ s p q, layer.Solution s p q ↔
    ∃ x, l.a.orbitProjection x = map q ∧ l.eval s p x = 0

variable {K : Type} [Group K] [TopologicalSpace K] [Space K] [LieGroup K]
  (l : EquationLayer I) (Utri : Set l.X)
  (c : K →G l.G) (j : K)

local notation "u" => (l.a.lin (c j) : l.X →L[ℝ] l.X)
local notation "v" => (l.b.lin (c j) : l.Y →L[ℝ] l.Y)

/-- Conditions to produce a partner by taking fixed configurations and
equations for a circle group K (with j its order-two element). -/
structure CircleStabilizer : Prop where
  rank : Module.finrank ℝ (Lie K) = 1
  sq : j * j = 1
  injective : Function.Injective c
  central : ∀ z g, c z * g = g * c z
  shift_eq_zero : ∀ z, l.a.shift (c z) = 0
  config_fixed : ∀ x : Fixed u, ∀ z, l.a.lin (c z) x = x
  eq_fixed : ∀ y : Fixed v, ∀ z, l.b.lin (c z) y = y

  tri_open : IsOpen Utri
  tri_stable : l.a.Stable Utri
  split : l.U = Utri \ (Fixed u : Set l.X)
  stab : ∀ x : Fixed u, x.val ∈ Utri → ∀ g, l.a.act g x = x → g ∈ Set.range c

  fixed_index_bound : (fixedPair u v (Degree.linearization l.a (l.f 0) 0)).index ≤ -3
  span : HasScalarSpan ((Subtype.val : Fixed u → l.X) ⁻¹' Utri)
    (fun i t x => proj v (l.probe i t x.val))

end Yamabe.Continuation.PerturbedEquations

end

end OAI
