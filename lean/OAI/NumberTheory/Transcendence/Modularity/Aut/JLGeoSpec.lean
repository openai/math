module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.BridgeForms
public import OAI.NumberTheory.Transcendence.Modularity.Aut.JLInterior
public import OAI.NumberTheory.Transcendence.Modularity.Aut.JLDefTrace

/-!
# Geometric trace identity on the split side

Auxiliary node. Proof uses complex modular curves. The node includes
neatness of e.g. principal level four.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Modularity.JL

open Nat (Primes)

def Ell (g : GLAd) (K : Subgroup GLAd) : Prop :=
  ∃ q : Primes, ∀ k ∈ K, ∀ y : GLq q, y * (g*k) q * y⁻¹ ∉ GLq.B q

class GeoTrace : Prop where
  neat : Neat Y (GLAd.Kp 4)
  trace {K : Subgroup GLAd} (hk : K.IsCO) (hn : Neat Y K)
    {g g' : GLAd} (eg : Ell g K) (eg' : Ell g' K)
    (hg : FiniteFix Y g K) (hg' : FiniteFix Y g' K)
    (a b : GLAd) (e : g' = a * b * a⁻¹ * b⁻¹ * g) :
    count Y g K - count Y g' K =
      -2 * ((A.rep 2).cosetTrace g K - (A.rep 2).cosetTrace g' K)

end OAI.NumberTheory.Transcendence.Modularity.JL
