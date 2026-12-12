module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.Core
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ArchReady
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkReader
public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketCancellation
import OAI.NumberTheory.Transcendence.MumfordTate.L.Denom

/-!
# Decay from fortification

The p-rescaling in the denominator bound implies decay in the Gauss
norm of both sections (also all regular functions).
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open Deep L Matrix Betti Polynomial LaurentSeries
open scoped PowerSeries

variable {p : Nat.Primes}

lemma denom_decay {s : ℚ⟦X⟧} (h : PSDenom s) :
    PX.Decays p (PowerSeries.rescale ((p : ℕ) : ℚ) s) := by
  let u : ℚˣ := Units.mk0 _ (Nat.cast_ne_zero.mpr p.property.ne_zero)
  change PX.Decays p (PowerSeries.rescale (u : ℚ) s)
  rw [← rescale_coe u]
  apply h.hasDenom.decays_rescale p
  change ((padicNorm p (p : ℕ) : ℚ) : ℝ) < 1
  rw [← Padic.eq_padicNorm, Rat.cast_natCast]
  exact Padic.norm_p_lt_one

lemma shape_decay {d : ℚ[X]} (h : Beacon.Shape p d) :
    PX.Decays p (algebraMap ℚ[X] ℚ⸨X⸩ d)⁻¹ := by
  obtain ⟨Q,hQ,rfl⟩ := h
  obtain ⟨v,hv⟩ : IsUnit (Q : ℤ⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coe, hQ]
    exact isUnit_one
  let f := PowerSeries.map (algebraMap ℤ ℚ)
  have hd : PSDenom (f v⁻¹.val) := by
    refine ⟨1,one_ne_zero,fun n => ?_⟩
    rw [Nat.cast_one, one_mul]
    unfold f
    rw [PowerSeries.coeff_map]
    exact isIntegral_algebraMap
  rw [map_mul,mul_inv]
  apply (PX.decaying p).mul_mem
  · rw [algebraMap_hahnSeries_apply,coe_X,HahnSeries.ofPowerSeries_X,HahnSeries.inv_single]
    exact LaurentDecay.single ..
  · let a : ℚ := (p : ℕ)
    have comp (r : ℚ[X]) :
        ((r.comp (C a * X) : ℚ[X]) : ℚ⟦X⟧) = PowerSeries.rescale a r := by
      induction r using Polynomial.induction_on' with
      | add _ _ hr hs => simp [hr,hs]
      | monomial n b =>
        have e : PowerSeries.rescale a (PowerSeries.C b) = PowerSeries.C b := by
          ext m
          cases m <;> simp [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
        simp [← C_mul_X_pow_eq_monomial, e]
    have hf : f v = ↑(Q.map (algebraMap ℤ ℚ)) := by
      rw [hv]
      ext
      rw [PowerSeries.coeff_map, coeff_coe, coeff_coe, coeff_map]
    rw [algebraMap_hahnSeries_apply,comp,← hf]
    change PX.Decays p _
    convert denom_decay (p := p) hd using 1
    apply inv_eq_of_mul_eq_one_right
    rw [← map_mul, ← map_mul, ← map_mul, Units.mul_inv, map_one, map_one, map_one]

theorem Setup.Capsule.decaying [StiffGeometry] [MarkerDenom] {S : Setup}
    (hf : S.Fortified p) {τ : ℂ} (r : S.Capsule τ) :
    B.Decaying p r.H.core := by
  have decay (i) : PX.Decays p (S.series r.e i) := by
    obtain ⟨s,h,e⟩ := MarkerDenom.series _ _ hf r.e i
    rw [e]
    exact denom_decay h
  refine ⟨(PX.decaysLine_iff ..).mpr (shape_decay hf.1), fun i => decay _, fun i => ?_⟩
  rw [r.H.core_wd, mulVec, dotProduct, map_sum]
  apply (PX.decaying p).sum_mem
  intro j _
  rw [map_mul]
  apply (PX.decaying p).mul_mem _ (decay _)
  exact LaurentDecay.polynomial _ (r.H.pairPoly i j)

end OAI.NumberTheory.Transcendence.MumfordTate.M
