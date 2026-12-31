module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.FuelAPI
public import OAI.NumberTheory.Langlands.BUP.UltraAPI
import OAI.NumberTheory.Langlands.BUP.Matches.UltraPhase
import OAI.NumberTheory.Langlands.Price.Display

/-!
# Eligibility from fuel

Repeat the real-price-perturbation argument
as in `Illum.Flier` / trailer forecasts,
but for arbitrary accelerations.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open DG Calibration _root_.Filter _root_.CategoryTheory Topology

variable {H : Ac.{0}} [Tensor H] [Abel H] [Measured H] [TensorMeasured H]
variable {I : Type} {U : UFrame I} [U.CI] [Serre.Available.{0}] [BUP.Law]
universe u
local notation "bank" => stepBank U (fun _ => H)

variable {b : Base (U.ranked (fun _ => H)).cat} {s : Format}
variable {x : Station b s} {χ : b.cat → ℝ} {L : ℝ}

lemma paid (h : UsesFuel x χ L) : Bound x.price χ L := by
  obtain ⟨C, t, d, _, _, K, a, g, _, ψ, cost, recv⟩ := h
  intro Y
  obtain ⟨X, ⟨e⟩⟩ := g.fits.valid.exists_rep (a.acc.untri.obj Y)
  rw [← g.display.mass Y, ← Price.mass_iso _ e]
  exact le_of_tendsto_of_tendsto' (recv Y X ⟨e.symm⟩).abs
    ((g.fits.tendsto_mass X).const_mul L)
    (fun i => (cost i).2 (X.val i))

variable [PowerAPI]

lemma offer (pos : 0 < L) (h : UsesFuel x χ L) :
    Quotes bank x χ (100 * L) := by
  obtain ⟨C, t, d, V, w, K, a, g, r, ψ, p, f⟩ := h
  have wire : a.Wired := ⟨g, r, fun i => (w i).engine, fun i => (w i).current⟩
  let δ (c : ℝ) (Y) := (x.price.Z Y).re + c * χ Y
  have send (c : ℝ) (hc : |c| * L ≤ 1/100) : Powered bank x (δ c) := by
    have cheap (i) : Bound (d i).price (c • ψ i) (1/100) := by
      intro X
      change |c * _| ≤ _
      rw [abs_mul]
      apply (mul_le_mul_of_nonneg_left ((p i).2 X) (abs_nonneg c)).trans
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hc ((d i).price.mass_nonneg X)
    refine PowerAPI.powered wire
      (fun i => (w i).spark ((V i).smul_mem _ (p i).1) (cheap i)) ?_
    intro Y X e
    unfold δ
    refine Tendsto.add ?_ ((f Y X e).const_mul c)
    rw [← g.display.charge Y, Price.Z_iso _ e.some]
    exact (Complex.continuous_re.tendsto _).comp (g.fits.tendsto_Z X)

  refine ⟨by positivity, _, _, send (100 * L)⁻¹ ?_, send 0 (by norm_num), ?_⟩
  · rw [abs_of_pos (by positivity)]
    apply le_of_eq
    field_simp
  · intro Y
    unfold δ
    rw [zero_mul, add_zero, add_sub_cancel_left]
    field_simp

variable (U H)

public theorem fuelAPI [Price.InitialAPI] : FuelAPI.{u} H U where
  quotes := offer
  dyadic := by
    intro x ι L P m k ψ ben fuel
    obtain ⟨K, c, B, pos, w⟩ := fuel
    refine ⟨?_, thrift_of_dyadic ben c pos ?_, thrift_of_dyadic ben c pos ?_⟩
    · obtain ⟨n, _, _, _, g, good, _, re, im⟩ := w.exists
      have p : 0 < B / (2^n)^m := by positivity
      exact ⟨g, good, _, offer p re, offer p im⟩
    · filter_upwards [w] with n h
      obtain ⟨z, zK, zT, g, _, eq, re, _⟩ := h
      refine ⟨z, zK, zT, ?_⟩
      rw [← eq]
      exact paid re
    · filter_upwards [w] with n h
      obtain ⟨z, zK, zT, g, _, eq, _, im⟩ := h
      refine ⟨z, zK, zT, ?_⟩
      rw [← eq]
      exact paid im

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
