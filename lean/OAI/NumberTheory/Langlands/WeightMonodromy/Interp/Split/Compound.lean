module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Order.Hom.PowersetCard
public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Split.Reduce
public import OAI.NumberTheory.Langlands.FRep.Exterior
public import OAI.NumberTheory.Langlands.CompoundMatrices
import OAI.NumberTheory.Langlands.FRep.MatrixIso

/-! Exterior powers supply the other characteristic coefficients. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Split

open ArithmeticGeometry.Langlands Langlands

section
variable {ι R : Type} [Fintype ι] [LinearOrder ι] [CommRing R]

open Set powersetCard

lemma wedge_coeff (M : Matrix ι ι R) (k : ℕ) (hk : k ≤ Fintype.card ι) :
    M.charpoly.coeff (Fintype.card ι - k) = (-1)^k * ∑ s : powersetCard ι k,
      (M.submatrix (ofFinEmbEquiv.symm s) (ofFinEmbEquiv.symm s)).det := by
  rw [Matrix.charpoly_coeff_eq_sum_minors M k hk]
  congr 1
  rw [Finset.sum_subtype (p := (· ∈ powersetCard ι k))
    (F := inferInstanceAs (Fintype (powersetCard ι k))) _ (by
      intro x; rw [Finset.mem_powersetCard,and_iff_right (Finset.subset_univ x)]; rfl)]
  refine Finset.sum_congr rfl fun s _ => Eq.symm ?_
  exact Matrix.det_submatrix_equiv_self (orderIsoOfFin s).toEquiv (M.submatrix Subtype.val Subtype.val)

variable {ℓ : ℕ} [Fact ℓ.Prime] (V : ZpMatRep ℓ (AbsGal ℚ) ι) (k : ℕ)

def cp : ZpMatRep ℓ (AbsGal ℚ) (powersetCard ι k) where
  toFun g := (V g).compound k
  map_one' := by rw [map_one,Matrix.compound_one]
  map_mul' x y := by rw [map_mul,Matrix.compound_mul]

open Langlands.FRep

lemma iso_cp : (V.barRep.exterior k).Iso (cp V k).barRep := by
  refine iso_of_toMatrix_eq ((ofMatrixBasis V.bar).exteriorPower k)
    (ofMatrixBasis (cp V k).bar) fun g => ?_
  refine (LinearMap.toMatrix_exteriorPower_map k (ofMatrixBasis V.bar)
    (ofMatrixBasis V.bar) (V.barRep.ρ g)).trans ?_
  rw [← toMatrix_apply,toMatrix_ofMatrixBasis,← toMatrix_apply,toMatrix_ofMatrixBasis]
  let f := (algebraMap ℚ_[ℓ] (QpBar ℓ)).comp (algebraMap ℤ_[ℓ] ℚ_[ℓ])
  exact (V g).compound_map k f

variable [PeriodRings] [GeoAPI] [Nonempty ι]

lemma lift_order (h : V.barRep.Geometric) (e : V.barRep.Effective) : Lift (start V h e) := by
  intro k'
  let k := k'.val
  have hk : k ≤ Fintype.card ι := Nat.le_of_lt_succ k'.isLt
  have iso := iso_cp V k
  have geo := iso.geometric_iff.mp (h.exterior k)
  have eff : (cp V k).barRep.Effective := by
    rw [Effective, ← iso.ht]
    intro τ i hi
    rw [h.ht_exterior] at hi
    obtain ⟨s,hs,rfl⟩ := Multiset.mem_map.mp hi
    exact Multiset.sum_nonneg fun n hn => e τ n
      (Multiset.mem_of_le (Multiset.mem_powersetCard.mp hs).1 hn)
  have : Nonempty (powersetCard ι k) := by
    obtain ⟨s,_,_,hs⟩ := Finset.exists_subsuperset_card_eq
      (Finset.empty_subset (Finset.univ : Finset ι)) (by simp) hk
    exact ⟨⟨s,hs⟩⟩
  let Y := start (cp V k) geo eff
  refine ⟨Y,fun p hp => ?_⟩
  have yg : p ∈ Y.good :=
    iso.good_iff.mp (((start V h e).good_place hp).exterior k)
  rw [Input.s,Y.a_of_mem yg,pow_one]
  change ((V (fr p)).charpoly.coeff (Fintype.card ι - k) : ℚ_[ℓ]) = _
  rw [wedge_coeff _ k hk,PadicInt.coe_mul,PadicInt.coe_pow,PadicInt.coe_neg,PadicInt.coe_one]
  rfl

end

theorem lift_start [PeriodRings] [GeoAPI] {ι : Type} [Fintype ι] [Nonempty ι] [dec : DecidableEq ι]
    {ℓ : ℕ} [Fact ℓ.Prime] (V : ZpMatRep ℓ (AbsGal ℚ) ι)
    (h : V.barRep.Geometric) (e : V.barRep.Effective) : Lift (start V h e) := by
  let o := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  have : dec = o.toDecidableEq := Subsingleton.elim ..
  subst dec
  exact lift_order V h e

end OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Split
