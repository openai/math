module

public import OAI.NumberTheory.Langlands.Uniformizer

import Mathlib.FieldTheory.Finiteness

/-!
# Ramification index and residue degree

Here both numbers depend only on the two fields, not on the embedding.
Thus we can define them (as total functions) without an algebra
assumption, then prove the usual API in presence of that assumption.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable (K L : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]

/-- Ramification index `e(L/K)`. -/
def ramIndex : ℕ :=
  Function.invFun (fun n : ℕ => ordRadius L n) ‖(uniformizer K : K)‖

/-- Residue degree `f(L/K)`. -/
@[expose] def resDegree : ℕ := Nat.log (resCard K) (resCard L)

variable [Algebra K L] [NormSMulClass K L]

omit [LocalFld K] in
private lemma resCard_eq : resCard L = resCard K ^ Module.finrank (resField K) (resField L) :=
  Module.natCard_eq_pow_finrank

lemma resDegree_eq_finrank : resDegree K L = Module.finrank (resField K) (resField L) := by
  rw [resDegree, resCard_eq K L, Nat.log_pow (one_lt_resCard K)]

lemma resCard_eq_pow : resCard L = resCard K ^ resDegree K L := by
  rw [resDegree_eq_finrank]; exact resCard_eq K L

lemma resDegree_pos : 0 < resDegree K L := by
  rw [resDegree_eq_finrank]
  exact Module.finrank_pos

lemma ord_algebraMap_uniformizer :
    ord L (algebraMap K L (uniformizer K)) = ramIndex K L := by
  let x := algebraMap K L (uniformizer K)
  have hx : x ≠ 0 := (map_ne_zero _).mpr (uniformizer K).ne_zero
  have hp : 0 < ordInt x := by
    rw [← WithTop.coe_lt_coe, coe_ordInt hx, WithTop.coe_zero, ord_pos]
    unfold x
    rw [norm_algebraMap'']
    exact norm_uniformizer_lt_one K
  let n := (ordInt x).toNat
  have he : ord L x = n := by
    rw [← coe_ordInt hx, ← WithTop.coe_natCast]
    exact congrArg _ (Int.toNat_of_nonneg hp.le).symm
  have hn : ‖(uniformizer K : K)‖ = ordRadius L n := by
    rw [← norm_algebraMap'' (L := L), ← he, ordRadius_ord]
  have hi : Function.Injective (fun n : ℕ => ordRadius L n) :=
    (ordRadius_strictAnti L).injective.comp Nat.cast_injective
  rw [ramIndex, hn, Function.leftInverse_invFun hi]
  exact he

lemma ramIndex_pos : 0 < ramIndex K L := by
  rw [← Nat.cast_pos (α := ℤ), ← WithTop.coe_lt_coe, WithTop.coe_zero, WithTop.coe_natCast,
    ← ord_algebraMap_uniformizer, ord_pos, norm_algebraMap'']
  exact norm_uniformizer_lt_one K

lemma norm_uniformizer_eq :
    ‖(uniformizer K : K)‖ = ‖(uniformizer L : L)‖ ^ ramIndex K L := by
  rw [← ordRadius_natCast, ← ord_algebraMap_uniformizer, ordRadius_ord, norm_algebraMap'']

lemma ord_algebraMap (x : K) : ord L (algebraMap K L x) = ramIndex K L • ord K x := by
  apply (ordRadius_strictAnti L).injective
  rw [ordRadius_ord, norm_algebraMap'', ← ordRadius_ord]
  induction ord K x with
  | top =>
    obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (ramIndex_pos K L).ne'
    rw [e, succ_nsmul, WithTop.add_top, ordRadius_top, ordRadius_top]
  | coe n =>
    rw [← WithTop.coe_nsmul, ordRadius_coe, ordRadius_coe, norm_uniformizer_eq K L,
      nsmul_eq_mul, zpow_mul, zpow_natCast]

end OAI.NumberTheory.Langlands
