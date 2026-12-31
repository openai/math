module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quorum

/-!
# Coupled labels on two arms

Given an offset set `Ω`, pick a large stripe of pairs of labels,
such that after moving within small level they are related by a
prescribed relative offset in `Ω`. This relationship is necessarily
up to noise.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open Topology.Langlands

open MGL Set MulOpposite _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} (l : S.Scope p)

local notation "X" => AutoSpace S.n F
local notation "H" => Offset S.n F
local notation "I" => (Bool × Unit)
local notation "Z" => Wall.Setting.Stone (l.setting I)

/-- Stripe criterion. -/
structure Apron (K N : Subgroup l.J) (D : Set X)
    (Ω : Jordan (Offset.Haar S.n F S.b)) (r : ℝ) where
  A : Set Z
  clopen : IsClopen A
  sep (j : I → l.J) : (∀ i, j i ∈ K) →
    ∀ d ∈ A, op j • d ∈ A → ∀ i, j i ∈ N
  align (x : I → X) :
    letI := (l.setting I).action
    l.ballot I x ∈ A →
      (∀ i, x i ∈ D) ∧
      ∃ j : I → l.J, (∀ i, j i ∈ N) ∧ ∃ g ∈ Ω,
        let y := op j • x
        (∀ i, y i ∈ D) ∧
        l.geometry.Blur (l.geometry.shift (y (false,())) g) (y (true,()))
  mask : LocallyConstant Z ℝ
  binary (d) : mask d = 0 ∨ mask d = 1
  hit (d) : mask d = 1 ↔ ∃ j : I → l.J, (∀ i, j i ∈ K) ∧ op j • d ∈ A
  volume : r * (Offset.Haar S.n F S.b).real Ω * l.geometry.vol.real K ≤ l.trace I mask

def ApronLaw : Prop :=
  ∀ K : Subgroup l.J, IsCO K → ∀ r : ℝ, r < 1 →
    ∃ D : Set X, IsCompact D ∧ ∃ V ∈ 𝓝 (1 : H),
      ∀ (Ω : Jordan (Offset.Haar S.n F S.b)), (Ω : Set H) ⊆ V →
      ∀ N : Subgroup l.J, IsCO N → N ≤ K → Nonempty (l.Apron K N D Ω r)

/-- Uniformly around any of a compact set of group elements. -/
def ApronWide : Prop :=
  ∀ K : Subgroup l.J, IsCO K → ∀ r : ℝ, r < 1 → ∀ T : Set H, IsCompact T →
    ∃ D : Set X, IsCompact D ∧ ∀ g ∈ T, ∃ V ∈ 𝓝 g,
      ∀ (Ω : Jordan (Offset.Haar S.n F S.b)), (Ω : Set H) ⊆ V →
      ∀ N : Subgroup l.J, IsCO N → N ≤ K → Nonempty (l.Apron K N D Ω r)

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
