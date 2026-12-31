module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedIntegral
import Mathlib.Topology.Algebra.Group.Quotient

/-! # Normalization factor -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E} {w : List (Step n E)}
  {X Y : Space k}

namespace J
variable (p k n σ)

lemma levelIndex_ne [Valid p k n σ] (t : ℕ) : levelIndex p k n σ t ≠ 0 := by
  let G := unit p k n σ
  let H := (congruence p k n σ t).subgroupOf G
  have : CompactSpace G := isCompact_iff_compactSpace.mp Valid.co.isCompact
  have : DiscreteTopology (G ⧸ H) :=
    QuotientGroup.discreteTopology
      ((isCO_congruence ..).isOpen.preimage continuous_subtype_val)
  have : Finite (G ⧸ H) := finite_of_compact_of_discrete
  exact Nat.card_pos (α := G ⧸ H) |>.ne'

omit [Finite E] in
lemma levelIndex_mul {t u : ℕ} (le : t ≤ u) :
    (congruence p k n σ u).relIndex (congruence p k n σ t) * levelIndex p k n σ t =
      levelIndex p k n σ u :=
  Subgroup.relIndex_mul_relIndex _ _ _ (congruence_anti le) congruence_le_unit

end OAI.NumberTheory.Langlands.LatticeModifications.J
