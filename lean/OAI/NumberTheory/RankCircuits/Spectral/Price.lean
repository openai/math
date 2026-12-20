module

public import OAI.NumberTheory.RankCircuits.Freeze.SpectrumWard
public import OAI.NumberTheory.RankCircuits.Place.API
import OAI.NumberTheory.RankCircuits.Grid.Adelic
import OAI.NumberTheory.RankCircuits.Place.Complete

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral.Spectrum

open Real Square Divisor

variable {K : Type} [Field K] [NumberField K]
variable {L Ω : Type*} [Fintype L] [DecidableEq L]

variable (s : Spectrum K L Ω)

theorem price_bound (u : Ω → K) (a : Divisor K) (ha : 0 ≤ a)
    (h : ∀ x, a.Cost (u x)) :
    rowPrice (s.mat u) ≤ a.deg + adelicCost K + 2*log s.den := by
  have := placeAPI
  let r := a.deg + adelicCost K
  have hr : 0 ≤ r := add_nonneg (by simpa using deg_mono ha) (adelicCost_nonneg _)
  obtain ⟨c,nz,hc⟩ := (Divisor.arch r-a).small (by simp [r])
  obtain ⟨ic,ac⟩ := cost_arch.mp (hc.mono (sub_le_self _ ha))
  have b x : (Divisor.arch r).Cost ((c • u) x) := by
    simpa only [sub_add_cancel] using! hc.mul (h x)
  have ld := Divisor.log_nat_nonneg s.den
  have house_den : house (s.den:K) ≤ log s.den := by
    refine house_le.mpr ⟨ld,fun _ => ?_⟩
    rw [map_natCast,Complex.norm_natCast,exp_log (Nat.cast_pos.mpr s.den_pos)]
  apply Clear.rowPrice_le (b := (s.den:K)*c)
  change Clear _ _ (r + _)
  refine ⟨mul_ne_zero (Nat.cast_ne_zero.mpr s.den_pos.ne') nz,
    (isIntegral_natCast _).mul ic,
    s.den_smul_int (fun x => (cost_arch.mp (b x)).1), ?_, ?_⟩
  · exact (house_mul ..).trans ((add_le_add house_den (house_le.mpr ⟨hr,ac⟩)).trans (by linarith))
  · rw [mul_smul,← map_smul]
    exact (rowHt_smul ..).trans ((add_le_add house_den (s.rowHt_spec hr
      (fun x => (cost_arch.mp (b x)).2))).trans_eq (by ring))

theorem price_uniform [Finite Ω] {u : Ω → K} {t : ℝ} (h : ∀ x, ht (u x) ≤ t) :
    rowPrice (s.mat u) ≤ Nat.card Ω * t + adelicCost K + 2*log s.den := by
  let := Fintype.ofFinite Ω
  have z (x) : 0 ≤ bill (u x) := bill_nonneg _
  refine (s.price_bound u (∑ x, bill (u x)) (Finset.sum_nonneg (fun x _ => z x))
    (fun x => (cost_bill _).mono (Finset.single_le_sum
      (f := fun y => bill (u y)) (fun y _ => z y) (Finset.mem_univ x)))).trans ?_
  rw [deg_sum, Nat.card_eq_fintype_card]
  gcongr
  simp_rw [← ht_eq]
  exact (Finset.sum_le_sum (fun x _ => h x)).trans (by simp)

end OAI.NumberTheory.RankCircuits.Spectral.Spectrum
