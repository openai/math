module

public import OAI.RingTheory.Frobenius.Completion
public import OAI.RingTheory.Frobenius.PartialDerivative

/-!
# Norms of derivations in finite p-rank

For a p-basis with distortion at most `a`, each Euler derivation
`x i * ∂/∂(x i)` has norm at most `a`. Expanding an arbitrary derivation
in the coordinate derivations then gives a bound in terms of its values
on the basis. In particular, derivations of a complete ultrametric
field of finite p-rank are bounded.
-/

public section

namespace OAI.RingTheory.Frobenius

open OAI.Analysis.Nonarchimedean

variable {E : Type*} [NormedField E] [IsUltrametricDist E]
  {p : ℕ} [Fact p.Prime] [CharP E p]
  {ι : Type*} [Finite ι] {x : ι → E}
  {a b : ℝ}

theorem PMonomialBound.norm_mul_partialDerivative_le
    (ha : PMonomialBound p x a) (hx : IsPBasis p x) (i : ι) (z : E) :
    ‖x i * hx.partialDerivative i z‖ ≤ a * ‖z‖ := by
  classical
  obtain ⟨c, rfl⟩ := hx.spanning z
  let := Fintype.ofFinite ι
  conv_lhs => rw [pSum_eq, map_sum, Finset.mul_sum]
  refine Ultrametric.sum (mul_nonneg ha.pos.le (norm_nonneg _)) fun e _ => ?_
  rw [AbsoluteDerivation.leibniz, AbsoluteDerivation.apply_pow_charP_eq_zero, zero_mul, add_zero,
    RingHom.id_apply,
    mul_left_comm, euler_pMonomial _ _ i (hx.partialDerivative_x i), mul_left_comm]
  exact (Ultrametric.mul (IsUltrametricDist.norm_natCast_le_one E _) (ha c e)).trans
    (one_mul _).le

variable {S : Type*} [SeminormedCommRing S] [IsUltrametricDist S]

theorem PMonomialBound.norm_derivation_le_of_map
    (ha : PMonomialBound p x a) (hx : IsPBasis p x) {f : E →+* S} (hf : ∀ y, ‖f y‖ ≤ ‖y‖)
    (D : AbsoluteDerivation f) (hb : 0 ≤ b) (hD : ∀ i, ‖D (x i)‖ ≤ b * ‖x i‖)
    (z : E) : ‖D z‖ ≤ a * b * ‖z‖ := by
  let := Fintype.ofFinite ι
  rw [hx.absoluteDerivation_eq_sum D z, mul_comm a b, mul_assoc]
  refine Ultrametric.sum (mul_nonneg hb (mul_nonneg ha.pos.le (norm_nonneg _))) fun i _ => ?_
  refine (Ultrametric.mul (hf _) (hD i)).trans ?_
  rw [mul_comm, mul_assoc, ← norm_mul]
  exact mul_le_mul_of_nonneg_left (ha.norm_mul_partialDerivative_le hx i z) hb

theorem PMonomialBound.norm_derivation_le
    (ha : PMonomialBound p x a) (hx : IsPBasis p x)
    (D : AbsoluteDerivation (RingHom.id E)) (hb : 0 ≤ b) (hD : ∀ i, ‖D (x i)‖ ≤ b * ‖x i‖)
    (z : E) : ‖D z‖ ≤ a * b * ‖z‖ :=
  ha.norm_derivation_le_of_map hx (fun _ => le_rfl) D hb hD z

variable [CompleteSpace E]

/-- Every derivation along a contracting map of a complete field of finite p-rank
into an ultrametric seminormed ring is bounded. -/
theorem exists_derivation_bound_of_contracting
    {f : E →+* S} (D : AbsoluteDerivation f) (hf : ∀ y, ‖f y‖ ≤ ‖y‖) (hp : pRank p E ≠ ⊤) :
    ∃ t : ℝ, ∀ z, ‖D z‖ ≤ t * ‖z‖ := by
  obtain ⟨n, x, hx⟩ := exists_isPBasis_of_finite_pRank hp
  obtain ⟨a, ha⟩ := hx.independent.exists_pMonomialBound
  obtain ⟨b, hb⟩ := (Set.finite_range (fun i => ‖D (x i)‖ / ‖x i‖)).bddAbove
  refine ⟨_, ha.norm_derivation_le_of_map hx hf D (le_max_right b 0) ?_⟩
  intro i
  rw [← div_le_iff₀ (norm_pos_iff.mpr (hx.ne_zero i))]
  exact (hb ⟨i, rfl⟩).trans (le_max_left _ _)

theorem exists_derivation_bound_of_finite_pRank
    (D : AbsoluteDerivation (RingHom.id E)) (hp : pRank p E ≠ ⊤) :
    ∃ t : ℝ, ∀ z, ‖D z‖ ≤ t * ‖z‖ :=
  exists_derivation_bound_of_contracting D (fun _ => le_rfl) hp

end OAI.RingTheory.Frobenius
