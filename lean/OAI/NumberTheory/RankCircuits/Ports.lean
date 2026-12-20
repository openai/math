module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Expect

@[expose] public section

namespace OAI.NumberTheory.RankCircuits

open Finset
open scoped BigOperators

/-- Permutation-labelled regular connected loopless multigraph on n vertices. -/
structure PortGraph (n D : ℕ) where
  perm : Fin D → Equiv.Perm (Fin n)
  symmetric (i j : Fin n) :
    #{k | perm k i = j} = #{k | perm k j = i}
  loopless (k : Fin D) (i : Fin n) : perm k i ≠ i
  connected (i j : Fin n) :
    Relation.ReflTransGen (fun x y => ∃ k, perm k x = y) i j

/-- Any class of finite tables. -/
abbrev TableClass := ∀ (S : Type) [Fintype S], (S → S → ℝ) → Prop

def PortGraph.Expands {n D : ℕ} (G : PortGraph n D) (admiss : TableClass) (C : ℝ) : Prop :=
  ∀ (S : Type) [Fintype S] (d : S → S → ℝ), admiss S d → ∀ f : Fin n → S,
    (𝔼 i, 𝔼 j, d (f i) (f j) ^ 2) ≤ C * 𝔼 i, 𝔼 k, d (f i) (f (G.perm k i)) ^ 2

def Ports (admiss : TableClass) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ, 0 < D ∧ ∀ K : ℕ, ∃ k ≥ K,
    ∃ G : PortGraph (2 ^ k) D, G.Expands admiss C

def NoPorts (admiss : TableClass) : Prop := ¬ Ports admiss

end OAI.NumberTheory.RankCircuits
