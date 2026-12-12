module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalAPI
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmTrace

/-!
# More local GL₂ specifications
-/

@[expose] public section
noncomputable section

open Nat (Primes)
open Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.Modularity.GLq

/-- Every element of the coset is elliptic. -/
def EllipticCoset {q} (g : GLq q) (H : Subgroup (GLq q)) : Prop :=
  ∀ x ∈ H, ∀ y : GLq q, y * (g * x) * y⁻¹ ∉ B q

class EllipticTrace : Prop where
  ps {q} {π : Rep.{0} ℂ (GLq q)} {α β} (hp : IsPS π α β)
      {H : Subgroup (GLq q)} (hH : H.IsCO) {g} (hg : EllipticCoset g H) :
    π.cosetTrace g H = 0
  st {q} {π : Rep.{0} ℂ (GLq q)} (h : Generic π) {χ} (hp : IsSt π χ)
      {H : Subgroup (GLq q)} (hH : H.IsCO) (hc : ∀ x : GLq q, x ∈ H → χ x.det = 1)
      {g} (hg : EllipticCoset g H) :
    π.cosetTrace g H = -χ g.det
  k_dim {q} {π : Rep.{0} ℂ (GLq q)} (h : π.IsAI) (hk : π.Fixed (K q) ≠ ⊥) :
    Module.finrank ℂ (π.Fixed (K q)) = 1

end OAI.NumberTheory.Transcendence.Modularity.GLq
