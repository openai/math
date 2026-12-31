module

public import OAI.NumberTheory.Langlands.PadicLocalField
public import OAI.NumberTheory.Langlands.RamificationIndices
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Basic valuation invariants of the p-adics
-/

public section

namespace OAI.NumberTheory.Langlands

variable (p : ℕ) [hp : Fact p.Prime]

lemma isUnif_padic : IsUnif (p : ℚ_[p]) := by
  have h : Irreducible (p : integers ℚ_[p]) := PadicInt.irreducible_p
  exact isUnif_iff.mpr h

@[simp] lemma resCard_padic : resCard ℚ_[p] = p := by
  have e : resField ℚ_[p] ≃+* ZMod p := PadicInt.residueField
  rw [resCard, Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card]

lemma norm_uniformizer_padic : ‖(uniformizer ℚ_[p] : ℚ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [← (isUnif_padic p).norm_eq, Padic.norm_p]

lemma ord_padic {x : ℚ_[p]} (hx : x ≠ 0) :
    ord ℚ_[p] x = Padic.valuation x := by
  apply (ordRadius_strictAnti ℚ_[p]).injective
  rw [ordRadius_ord, ordRadius_coe, Padic.norm_eq_zpow_neg_valuation hx,
    norm_uniformizer_padic, inv_zpow, zpow_neg]

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    [Algebra ℚ_[p] K] [NormSMulClass ℚ_[p] K]

lemma ord_p : ord K (p : K) = ramIndex ℚ_[p] K := by
  rw [← map_natCast (algebraMap ℚ_[p] K), ord_algebraMap, (isUnif_padic p).ord_eq]
  simp

end OAI.NumberTheory.Langlands
