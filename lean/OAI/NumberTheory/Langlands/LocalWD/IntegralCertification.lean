module

public import OAI.NumberTheory.Langlands.IntegralAPI
public import OAI.NumberTheory.Langlands.LocalWDAPI
public import OAI.NumberTheory.Langlands.RawAPI
public import OAI.NumberTheory.Langlands.GeoAPI
import OAI.ArithmeticGeometry.Langlands.PlusSt.Slope
import OAI.NumberTheory.Langlands.FRep.LocalBasic
import OAI.ArithmeticGeometry.Langlands.PClosure
import OAI.ArithmeticGeometry.Langlands.PEmbeddingSurjective
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.CommonPower
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Integral slopes

Reduce to effective case by twisting and duality.
Apply the positive-period bound to eigenvalues.
-/

namespace OAI.NumberTheory.Langlands.LocalWD

open ArithmeticGeometry.Langlands

open PlusSt WeilDegree LocalWeil Module

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {p : ℕ} [Fact p.Prime] {w : LocalWeil K} {x : QpBar p}

private theorem inertia_bound (D : WD (QpBar p) (LocalWeil K))
    (hw : deg w = 0) (hx : x ∈ D.r.roots w) : ‖x‖ ≤ 1 := by
  obtain ⟨n,hn,h⟩ := D.openKer.exists_power
  have a : D.r.ρ (w^n) = D.r.ρ 1 := by
    rw [map_pow, h w 1 (by simpa using hw), map_one, one_pow]
  have b : D.r.roots (w^n) = D.r.roots 1 := by
    simp only [FRep.roots, FRep.charpoly, a]
  rw [FRep.roots_pow, FRep.roots_one_group] at b
  have c : x^n ∈ Multiset.replicate D.r.dim 1 :=
    b ▸ Multiset.mem_map.mpr ⟨x,hx,rfl⟩
  apply le_of_pow_le_pow_left₀ hn.ne' zero_le_one
  rw [← norm_pow, (Multiset.mem_replicate.mp c).2, norm_one, one_pow]

private theorem eigenrow {ι k : Type} [Fintype ι] [DecidableEq ι] [Field k]
    {A : Matrix ι ι k} {z : k} (h : z ∈ A.charpoly.roots) :
    ∃ v : Matrix Unit ι k, v ≠ 0 ∧ v * A = z • v := by
  rw [Polynomial.mem_roots A.charpoly_monic.ne_zero, Polynomial.IsRoot, Matrix.eval_charpoly,
    ← Matrix.exists_vecMul_eq_zero_iff] at h
  obtain ⟨v,n,e⟩ := h
  rw [Matrix.vecMul_sub, sub_eq_zero] at e
  refine ⟨Matrix.of fun _ => v, fun h => n (congrArg (fun m => m ()) h), ?_⟩
  ext i j
  change Matrix.vecMul v A j = z * v j
  rw [← e, Matrix.scalar_apply, Matrix.vecMul_diagonal, mul_comm]

variable [PeriodRings] [LocalWDData] [LocalWDTheory] [FF.Theory]
  [FF.Theta] [FF.TLaws] [LocalWDRawAPI]
  {X : FRep (QpBar p) (AbsGal K)} (hX : X.LocalGeometric)

include hX

private theorem effective (ht : ∀ τ i, i ∈ X.localHT τ → 0 ≤ i)
    (hw : 0 ≤ deg w) (hx : x ∈ X.localWD.r.roots w) : ‖x‖ ≤ 1 := by
  rcases hw.eq_or_lt with hw | hw
  · exact inertia_bound _ hw.symm hx
  by_cases hp : (resChar K).val = p
  swap
  · exact (hX.norm_eq_one_of_mem_localWD_roots hp hx).le
  let b := finBasis (QpBar p) X
  let d := finBasisOfFinrankEq (QpBar p) X.localWD hX.localWD_dim
  obtain ⟨F,hF,rel,-⟩ := X.localWD.exists_frobRoot_matrix hp w hw d
  have fin : (⋃ τ, {i | i ∈ X.localHT τ}).Finite :=
    Set.finite_iUnion fun τ => (X.localHT τ).finite_toSet
  obtain ⟨n,m⟩ := fin.bddAbove
  have htn : ∀ τ i, i ∈ X.localHT τ → i ∈ Set.Icc 0 (n.toNat : ℤ) :=
    fun τ i hi => ⟨ht τ i hi, (m (Set.mem_iUnion.mpr ⟨τ,hi⟩)).trans (Int.self_le_toNat _)⟩
  obtain ⟨_,_,⟨r⟩⟩ := hX.localWD_rawFrame b d _ htn _ (isometry_pClosure K p hp) w hw F hF rel
  rw [FRep.roots, FRep.charpoly, ← LinearMap.charpoly_toMatrix _ d, ← hF] at hx
  obtain ⟨v,hv,e⟩ := eigenrow hx
  exact r.bound hv e

variable [GeoAPI]

private theorem upper (a : ℤ) (ha : ∀ τ i, i ∈ X.localHT τ → a ≤ i)
    (hw : 0 ≤ deg w) (hx : x ∈ X.localWD.r.roots w) :
    ‖x‖ ≤ ‖(q (LocalWeil K) : QpBar p)‖ ^ (deg w * a) := by
  have ht : ∀ τ i, i ∈ (X.tate (-a)).localHT τ → 0 ≤ i := by
    intro τ
    rw [hX.localHT_tate]
    rintro i hi
    obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hi
    simpa [← sub_eq_add_neg] using ha τ j hj
  let t := qUnit (LocalWeil K) (QpBar p) ^ (-a)
  have he : unramChar _ t w * x ∈ (X.tate (-a)).localWD.r.roots w := by
    rw [(hX.localWD_tate _).r.roots]
    change _ ∈ (X.localWD.r.twist (unramChar _ t)).roots _
    rw [FRep.roots_twist]
    exact Multiset.mem_map.mpr ⟨x,hx,rfl⟩
  have b := effective (hX.tate _) ht hw he
  unfold t at b
  rw [norm_mul, unramChar_apply, Units.val_zpow_eq_zpow_val, coe_qUnit, ← zpow_mul,
    mul_comm (-a), mul_neg, norm_zpow, zpow_neg] at b
  exact (inv_mul_le_one₀ (zpow_pos (norm_pos_iff.mpr (cast_q_ne_zero _)) _)).mp b

private theorem lower (b : ℤ) (hb : ∀ τ i, i ∈ X.localHT τ → i ≤ b)
    (hw : 0 ≤ deg w) (hx : x ∈ X.localWD.r.roots w) :
    ‖(q (LocalWeil K) : QpBar p)‖ ^ (deg w * b) ≤ ‖x‖ := by
  have ht : ∀ τ i, i ∈ X.dual.localHT τ → -b ≤ i := by
    intro τ i hi
    rw [hX.localHT_dual, Multiset.mem_map] at hi
    obtain ⟨j,hj,rfl⟩ := hi
    exact neg_le_neg (hb τ j hj)
  have he : x⁻¹ ∈ X.dual.localWD.r.roots w := by
    rw [hX.localWD_dual.r.roots]
    change _ ∈ X.localWD.r.dual.roots _
    rw [FRep.roots_dual]
    exact Multiset.mem_map.mpr ⟨x,hx,rfl⟩
  have a := upper hX.dual (-b) ht hw he
  rw [norm_inv, mul_neg, zpow_neg] at a
  have hx0 : x ≠ 0 := by rintro rfl; exact X.localWD.r.zero_notMem_roots _ hx
  exact (inv_le_inv₀ (norm_pos_iff.mpr hx0)
    (zpow_pos (norm_pos_iff.mpr (cast_q_ne_zero _)) _)).mp a

omit hX

public theorem getIntegral : LocalWDIntegralAPI where
  norm_le_of_mem_localWD_roots h a ha _ hw _ hx := upper h a ha hw hx
  le_norm_of_mem_localWD_roots h b hb _ hw _ hx := lower h b hb hw hx

end OAI.NumberTheory.Langlands.LocalWD
