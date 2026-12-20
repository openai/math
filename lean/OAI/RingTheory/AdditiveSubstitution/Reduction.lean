module

public import OAI.RingTheory.AdditiveSubstitution.Integral
public import OAI.Analysis.Nonarchimedean.Reduction.Polynomial
public import OAI.Analysis.Nonarchimedean.Reduction.ZeroExtension

/-!
# Reduction and lifting of additive substitutions

An integral substitution reduces to a separable additive substitution of the same degree.
We also lift the series that become polynomial under the residue substitution.
-/

@[expose] public section

noncomputable section

namespace OAI.RingTheory.AdditiveSubstitution
namespace Integral

open OAI.Analysis.Nonarchimedean BoundedSeries Reduction

variable {p : ℕ} {K L : Type*}
    [NormedField K] [IsUltrametricDist K]
    [NormedField L] [IsUltrametricDist L]
    (A B : Integral p K)

/-- Reduction of a substitution with good reduction. -/
def reduction : AdditiveSubstitution p (ResidueRing K) where
  twist := A.twist
  cover := residuePolynomial A.cover
  isAdditive := isAdditivePolynomial_residuePolynomial A.isAdditive
  linear_ne_zero := by rw [coeff_residuePolynomial]; exact residue_ne_zero.mpr A.linear_unit

@[simp] theorem twist_reduction : A.reduction.twist = A.twist := rfl
theorem cover_reduction : A.reduction.cover = residuePolynomial A.cover := rfl

theorem reduceCoeff_cover : reduceCoeff (ofPolynomial A.cover) = A.reduction.cover :=
  reduceCoeff_ofPolynomial A.integral

theorem natDegree_cover_reduction : A.reduction.cover.natDegree = A.cover.natDegree :=
  natDegree_residuePolynomial A.leading_unit

@[simp] theorem reduction_id : (id p K).reduction = AdditiveSubstitution.id p (ResidueRing K) :=
  AdditiveSubstitution.ext rfl residuePolynomial_X

theorem reduction_map (φ : K →+*₁ L) : (A.map φ).reduction = A.reduction.map (ResidueRing.map φ) :=
  AdditiveSubstitution.ext rfl (residuePolynomial_map φ A.integral)

open Polynomial in
/-- Lift a residue substitution to a substitution with good reduction. -/
theorem exists_reduction (D : AdditiveSubstitution p (ResidueRing K)) : ∃ A :
    Integral p K, A.reduction = D := by
  obtain ⟨c,hc,he,hs⟩ := exists_residuePolynomial D.cover
  have hn i (hi : c.coeff i ≠ 0) : D.cover.coeff i ≠ 0 :=
    mem_support_iff.mp (hs ▸ mem_support_iff.mpr hi)
  have hu i (hi : D.cover.coeff i ≠ 0) : ‖c.coeff i‖ = 1 :=
    residue_ne_zero.mp (by rw [← coeff_residuePolynomial, he]; exact hi)
  have hl : c.coeff 1 ≠ 0 := norm_ne_zero_iff.mp ((hu 1 D.linear_ne_zero).trans_ne one_ne_zero)
  exact ⟨{
    twist := D.twist
    cover := c
    isAdditive := fun i hi => D.isAdditive i (hn i hi)
    linear_ne_zero := hl
    integral := hc
    linear_unit := hu _ D.linear_ne_zero
    leading_unit := hu _ (hn _ (leadingCoeff_ne_zero.mpr
      (fun h => hl (by rw [h, coeff_zero]))))
  }, AdditiveSubstitution.ext rfl he⟩

variable [Fact p.Prime] [CharP K p]

theorem reduceCoeff_twistedMap (f : BoundedSeries K) :
    reduceCoeff (A.twistedMap f) = A.reduction.twistedMap (reduceCoeff f) := by
  rcases le_or_gt ‖f‖ 1 with hf | hf
  · rw [twistedMap_apply, reduceCoeff_reparam A.constantCoeff_cover A.integral (norm_mapFrobenius_le_one p _ hf),
        reduceCoeff_cover, reduceCoeff_mapFrobenius p _ hf,
    AdditiveSubstitution.twistedMap_apply, twist_reduction]
  · rw [reduceCoeff_of_gt hf, map_zero]
    exact reduceCoeff_of_gt (by rw [norm_twistedMap]; exact one_lt_pow₀ hf A.q_ne_zero)

theorem reduceCoeff_coordinate : reduceCoeff A.coordinate = A.reduction.coordinate := by
  apply A.reduction.twistedMap_injective
  rw [← reduceCoeff_twistedMap, twistedMap_coordinate, reduceCoeff_pow norm_X_le, reduceCoeff_X,
    AdditiveSubstitution.twistedMap_coordinate, twist_reduction]

theorem reduction_trans : (A.trans B).reduction = A.reduction.trans B.reduction := by
  refine AdditiveSubstitution.ext rfl ?_
  apply Polynomial.coe_injective
  rw [← reduceCoeff_cover, ofPolynomial_cover_trans, reduceCoeff_twistedMap, reduceCoeff_cover,
    AdditiveSubstitution.twistedMap_coe, AdditiveSubstitution.cover_trans]

theorem reduceCoeff_mem_polynomialSubring {f : BoundedSeries K} (hf : f ∈ A.tateSubring) :
    reduceCoeff f ∈ A.reduction.polynomialSubring := by
  rw [AdditiveSubstitution.mem_polynomialSubring_iff, ← reduceCoeff_twistedMap]
  exact IsTate.reduceCoeff hf

theorem reduceCoeff_ne_zero {f : BoundedSeries K} (hf : f ∈ A.tateSubring) :
    reduceCoeff f ≠ 0 ↔ ‖f‖ = 1 := by
  refine ⟨norm_eq_of_reduceCoeff_ne_zero, fun hn he => ?_⟩
  have ht : IsTate (A.twistedMap f) := hf
  exact ht.reduceCoeff_ne_zero.mpr (by rw [norm_twistedMap, hn, one_pow])
    (by rw [reduceCoeff_twistedMap, he, map_zero])

theorem reduceCoeff_eq_reduceCoeff_iff {f g : BoundedSeries K}
    (hf : f ∈ A.tateSubring) (hg : g ∈ A.tateSubring) (hn : ‖f‖ ≤ 1) (hm : ‖g‖ ≤ 1) :
    reduceCoeff f = reduceCoeff g ↔ ‖f - g‖ < 1 := by
  refine ⟨fun he => ?_, reduceCoeff_eq_of_norm_sub_lt⟩
  have hle : ‖f - g‖ ≤ 1 := (UnitBall.subring _).sub_mem hn hm
  refine hle.lt_of_ne fun h => (A.reduceCoeff_ne_zero (A.tateSubring.sub_mem hf hg)).mpr h ?_
  rw [reduceCoeff_sub hn hm, he, sub_self]

theorem exists_reduceCoeff {z} (hz : z ∈ A.reduction.polynomialSubring) :
    ∃ f ∈ A.polynomialSubring, ‖f‖ ≤ 1 ∧ reduceCoeff f = z := by
  let S := (A.polynomialSubring.comap UnitBall.coe).map (residueSeries.comp ResidueRing.mk)
  have mono {f} (hf : f ∈ A.polynomialSubring) (hn : ‖f‖ ≤ 1) : reduceCoeff f ∈ S :=
    ⟨⟨f,hn⟩, hf, by rw [reduceCoeff, residue_of_le hn]; rfl⟩
  have le : A.reduction.polynomialSubring ≤ S := by
    apply A.reduction.polynomialSubring_le
    · intro a
      obtain ⟨a,ha,rfl⟩ := exists_residue a
      rw [← reduceCoeff_C]
      exact mono (A.C_mem_polynomialSubring _) (by rwa [norm_C])
    · rw [← reduceCoeff_X]; exact mono A.X_mem_polynomialSubring norm_X_le
    · rw [← reduceCoeff_coordinate]; exact mono A.coordinate_mem_polynomialSubring A.norm_coordinate_le
  obtain ⟨f,hf,he⟩ := le hz
  exact ⟨f, hf, f.norm_le, by rw [reduceCoeff, residue_coe]; exact he⟩

theorem exists_reduceCoeff_constantCoeff_zero {z} (hz : z ∈ A.reduction.polynomialSubring)
    (h0 : PowerSeries.constantCoeff z = 0) :
    ∃ f ∈ A.polynomialSubring, ‖f‖ ≤ 1 ∧ reduceCoeff f = z ∧ constantCoeff f = 0 := by
  obtain ⟨f,hf,hn,rfl⟩ := A.exists_reduceCoeff hz
  have h : ‖C (constantCoeff f)‖ ≤ 1 := by
    rw [norm_C]; exact (constantCoeff.norm_le _).trans hn
  refine ⟨f - C (constantCoeff f), A.polynomialSubring.sub_mem hf (A.C_mem_polynomialSubring _),
    (UnitBall.subring _).sub_mem hn h, ?_, ?_⟩
  · rw [reduceCoeff_sub hn h, reduceCoeff_C, ← constantCoeff_reduceCoeff hn, h0, map_zero, sub_zero]
  · rw [map_sub, constantCoeff_C, sub_self]

end Integral

end OAI.RingTheory.AdditiveSubstitution
