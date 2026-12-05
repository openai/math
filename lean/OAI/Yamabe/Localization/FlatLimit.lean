module
public import OAI.Yamabe.Localization.SmallEnergyBounds
public import OAI.Yamabe.Manifolds.Bundle.SmoothConvergence
public import OAI.Yamabe.Monopole.Pullback
import OAI.Yamabe.Localization.DensityNaturality
import OAI.Yamabe.Localization.LimitDensity
import OAI.Yamabe.Localization.EnergyConvergence
import OAI.Yamabe.Localization.LimitVolume
import OAI.Yamabe.Monopole.DualityComponents
import OAI.Yamabe.Manifolds.Bundle.Basic

namespace OAI

/-!
The spinor vanishes and the connection is flat in the limit of vanishing energy.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public noncomputable section
namespace Yamabe.Localization.Seam

open Frontier
open Filter Topology Set MeasureTheory Manifolds Monopole
open scoped Yamabe.NormedInstances

venues X E

variable
    {q : Equation X} {B : Bundle X SpinGaugeGroup} (bundle : B.Regular ⊤) (eqn : q.RegularBackground B.rotationBundle)
    {I : Type} {l : Filter I} [l.NeBot] {L : ℝ}
    {ε : I → ℝ} (he : Tendsto ε l (𝓝 0))
    {z : I → Configuration X}
    (hz : ∀ᶠ i in l, B.SmoothConfig ⊤ (z i) ∧ SmallEnergyOn q B (z i) L (ε i) univ)
    {W : Set X} (hw : IsOpen W)
    {u : I → X → SpinGaugeGroup} (hu : ∀ᶠ i in l, B.GaugeOn B ⊤ (u i) W)
    {z₀ : Configuration X} (hc : B.ConfigConvergesOn l ⊤ (fun i => B.act B (u i) (z i)) z₀ W)
include bundle eqn he hz hw hu hc

private lemma vanish (x : X) (hx : x ∈ W) (a : DensityComponent) :
    a.mag q B z₀ x = 0 ∧
    Tendsto (fun p => a.mag q B (z p.1) p.2) (l ×ˢ 𝓝 x) (𝓝 0) := by
  have hlim : Tendsto (fun p => a.mag q B (z p.1) p.2) (l ×ˢ 𝓝 x)
      (𝓝 (a.mag q B z₀ x)) := by
    refine (a.limit_mag bundle eqn hw hc hx).congr' ?_
    filter_upwards [tendsto_fst.eventually hu, tendsto_fst.eventually hz,
      tendsto_snd.eventually (eventually_mem_set.mpr (hw.mem_nhds hx))]
        with p hp hz' hx'
    exact a.mag_gauge bundle hz'.1 hw hp hx'
  suffices e : a.mag q B z₀ x = 0 from ⟨e, e ▸ hlim⟩
  obtain ⟨fin,pos⟩ := vol_props eqn (bundle.push SpinGaugeGroup.rot)
  apply eq_zero_of_pow_eq_zero (n := a.power)
  refine density_zero (f := fun i => a.den q B (z i))
    q.metric.volumeMeasure (a.nonneg q B z₀ x) (hlim.pow _) he ?_
  filter_upwards [hz] with i hi
  exact ⟨a.continuous_den bundle eqn hi.1, fun K hK => a.bound hi.2 K hK (subset_univ K)⟩

/-- A smooth-gauge limit as dim energy bounds vanish is spinless and flat. -/
theorem smallEnergy_limitFlat :
    (∀ x ∈ W, z₀.v x = 0) ∧ (∀ x ∈ W, B.adjointGaugeBundle.curvature z₀.A x = 0) := by
  have hzero (x) (hx : x ∈ W) (a : DensityComponent) : a.mag q B z₀ x = 0 :=
    (vanish bundle eqn he hz hw hu hc x hx a).1
  refine ⟨fun x hx => norm_eq_zero.mp (hzero x hx .spin), fun x hx => ?_⟩
  have sd : q.Fplus B z₀.A x = 0 := norm_eq_zero.mp (hzero x hx .sd)
  have asd : q.Fminus B z₀.A x = 0 := norm_eq_zero.mp (hzero x hx .asd)
  have inv : (q.solderForm x).IsInvertible :=
    (eqn.solder x (mem_univ x)).2.self_of_nhdsWithin (mem_insert _ _)
  obtain ⟨C,_,h⟩ := DualityComponents.exists_norm_le_via (E := E) (V := Monopole.GaugeAlgebra)
  have e := h (q.solderForm x) inv (B.adjointGaugeBundle.curvature z₀.A x)
  change _ ≤ _ * C * (‖q.Fplus B z₀.A x‖ + ‖q.Fminus B z₀.A x‖) at e
  simpa [sd, asd] using e

theorem smallEnergy_limitSmall :
    ∀ K, IsCompact K → K ⊆ W → ∀ δ > 0, ∀ᶠ i in l, ∀ x ∈ K,
      ‖q.Fplus B (z i).A x‖ + ‖q.Fminus B (z i).A x‖ ≤ δ := by
  intro K hK hs δ hp
  let S : Set (I × X) := {p |
    DensityComponent.sd.mag q B (z p.1) p.2 + DensityComponent.asd.mag q B (z p.1) p.2 ≤ δ}
  have hS : S ∈ l ×ˢ 𝓝ˢ K := by
    rw [hK.prod_nhdsSet_eq_biSup l]
    simp only [Filter.mem_iSup]
    intro x hx
    have m := vanish bundle eqn he hz hw hu hc x (hs hx)
    exact ((m .sd).2.add (m .asd).2) (ge_mem_nhds (by simpa using hp))
  obtain ⟨s,h₁,V,h₂,h⟩ := mem_prod_iff.mp hS
  filter_upwards [h₁] with i hi x hx
  exact @h (i,x) ⟨hi, subset_of_mem_nhdsSet h₂ hx⟩

end Yamabe.Localization.Seam

end
end OAI
