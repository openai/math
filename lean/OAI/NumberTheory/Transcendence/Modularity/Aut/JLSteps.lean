module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.JLStatement
public import OAI.NumberTheory.Transcendence.Modularity.Aut.JLThin
public import OAI.NumberTheory.Transcendence.Modularity.Aut.JLQuatMatch

/-!
# Auxiliary nodes for transfer

TraceIdentity is the output of the comparison of the two trace
formulas followed by spectral isolation. Density is the key
multiplicity growth estimate. The public nodes in Statement will
be derived using these inputs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.JL

open Nat (Primes)

/-- Local tests used for global trace comparison:
deep enough for the neatness trick at level four. -/
def TestPair {q : Primes} (g : GLq q) (K : Subgroup (GLq q))
    (d : Dq q) (H : Subgroup (Dq q)) : Prop :=
  Match g K d H ∧ K ≤ GLq.Kp q ((4:ℕ).factorization q)

class Density : Prop where
  thin {S : Finset Primes} (D : Definite S)
      (τ : Rep.{0} ℂ (GLAd.Away S)) (ht : τ.IsAI) :
    SliceThin (fun (d : DR S) H => (D.M τ).cosetTrace d (box H))

/-- Trace identities for matched tests. -/
class TraceIdentity : Prop where
  transfer {S : Finset Primes} (D : Definite S) (hs : S.Nonempty) (f : NF 0)
      {g : (q : S) → GLq q} {K : (q : S) → Subgroup (GLq q)}
      {d : DR S} {H : (q : S) → Subgroup (Dq q)}
      (hm : ∀ q, TestPair (g q) (K q) (d q) (H q)) :
    (D.transfer f).cosetTrace d (box H) =
      - ∏ q : S, (f.loc q).cosetTrace (g q) (K q)
  outside {S : Finset Primes} (D : Definite S) (hs : S.Nonempty)
      (τ : Rep.{0} ℂ (GLAd.Away S)) (ht : τ.IsAI)
      (nc : ∃ x y, ¬Commute (τ.ρ x) (τ.ρ y))
      (absent : ¬ ∃ f : NF 0, τ.IsEquiv (f.away S))
      {g : (q : S) → GLq q} {K : (q : S) → Subgroup (GLq q)}
      {d : DR S} {H : (q : S) → Subgroup (Dq q)}
      (hm : ∀ q, TestPair (g q) (K q) (d q) (H q)) :
    (D.M τ).cosetTrace d (box H) = 0

end OAI.NumberTheory.Transcendence.Modularity.JL
