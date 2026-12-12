module

public import OAI.NumberTheory.Transcendence.Modularity.GalEC.Recipe
public import OAI.NumberTheory.Transcendence.Modularity.EC.TateCurve
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Evaluation

/-!
# Tate curve with prescribed j
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.EC

open IsLocalRing PowerSeries WeierstrassCurve

open TateCurve

structure Cusp (q : Nat.Primes) where
  ev : ℤ⟦X⟧ →+* ℤ_[q]
  ne : ev X ≠ 0
  small : residue _ (ev X) = 0

namespace Cusp

variable {q : Nat.Primes} (c : Cusp q)

def inj := (algebraMap ℤ_[q] ℚ_[q]).comp c.ev

lemma unitX : IsUnit (c.inj X) :=
  isUnit_iff_ne_zero.mpr (fun h => c.ne
    (IsFractionRing.injective ℤ_[q] ℚ_[q] (h.trans (map_zero _).symm)))

def eqn : Equation q where
  M := W.map c.ev
  elliptic := TateCurve.elliptic _ c.unitX

lemma eqn_generic : c.eqn.generic = curve c.inj c.unitX := rfl

lemma eqn_j : c.eqn.generic.j * c.inj jInv = 1 := by rw [eqn_generic, j_mul]

lemma c4 : IsUnit c.eqn.M.c₄ := by
  change IsUnit (W.map _).c₄
  rw [map_c₄]
  exact unit_c4.map _

lemma eqn_special : c.eqn.reduction = ⟨1,0,0,0,0⟩ :=
  special ((residue _).comp c.ev) c.small

private lemma specialize (x : ℤ_[q]) (hx0 : x ≠ 0) (hx : ‖x‖ < 1) :
    ∃ i : ℤ⟦X⟧ →+* ℤ_[q], i jInv = x := by
  have : Invertible (coeff 1 jInv) := IsUnit.invertible (by simp)
  have h : HasEval x := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx
  have : IsLinearTopology ℤ_[q] ℤ_[q] := IsLinearTopology.mk_of_hasBasis _
    (show IsAdic (Ideal.span {x}) from Arith.Local.isAdic_span hx0 hx).hasBasis_nhds_zero
  refine ⟨(aeval (R := ℤ) h).toRingHom.comp
    (substAlgHom (HasSubst.substInv jInv)).toRingHom, ?_⟩
  rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, AlgHom.coe_toRingHom, coe_substAlgHom,
    subst_substInv_right _ constant_jInv]
  rw [← Polynomial.coe_X, aeval_coe, Polynomial.aeval_X]

lemma of_large_j (x : ℚ_[q]) (hx : 1 < ‖x‖) :
    ∃ c : Cusp q, c.eqn.generic.j = x := by
  have hn : x⁻¹ ≠ 0 := inv_ne_zero (norm_pos_iff.mp (zero_lt_one.trans hx))
  have hs : ‖x⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hx
  let y : ℤ_[q] := ⟨x⁻¹,hs.le⟩
  have hy : y ≠ 0 := fun h => hn (congrArg Subtype.val h)
  obtain ⟨i,hi⟩ := specialize y hy hs
  obtain ⟨u,hu⟩ := delta_eq
  have hz : y * i W.c₄ ^ 3 = i X * i u := by
    rw [← hi, ← map_pow, ← map_mul, jInv_mul, hu, map_mul]
  have h0 : i X ≠ 0 := left_ne_zero_of_mul (hz ▸
    mul_ne_zero hy (pow_ne_zero _ (unit_c4.map i).ne_zero))
  have hr : residue _ (i X) = 0 := by
    by_contra he
    have hunit := ((isUnit_map_iff (residue _) _).mp (isUnit_iff_ne_zero.mpr he)).mul (u.isUnit.map i)
    rw [← hz] at hunit
    exact hs.ne (PadicInt.isUnit_iff.mp (isUnit_of_dvd_unit (dvd_mul_right ..) hunit))
  let c : Cusp q := ⟨i,h0,hr⟩
  refine ⟨c, mul_right_cancel₀ hn ?_⟩
  rw [mul_inv_cancel₀ (norm_pos_iff.mp (zero_lt_one.trans hx)),
    show x⁻¹ = c.inj jInv from congrArg Subtype.val hi.symm, c.eqn_j]

end Cusp
end OAI.NumberTheory.Transcendence.Modularity.EC
