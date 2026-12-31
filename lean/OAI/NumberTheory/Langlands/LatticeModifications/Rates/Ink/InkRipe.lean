module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Paint
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Ink.InkZoom
public import OAI.NumberTheory.Langlands.LatticeModifications.Ripe
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Big
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Coarse ink readiness
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Ink
open Real Compression Filter

public theorem prepared (t : Tuner) (ι : Type) [Fintype ι] [Nonempty ι] :
    ∀ᶠ s in atTop,
      log (Nat.card (label t ι s)) ≤ s ^ (1.5 : ℝ) ∧
      ∀ k : ℕ, (k : ℝ) ≤ s ^ (0.25 : ℝ) →
        RipeAt (zoom s) (body s) (msg t ι s k) := by
  have hc := tendsto_log_atTop.eventually (eventually_ge_atTop (t.width ι).C)
  have hd := tendsto_log_atTop.eventually (eventually_ge_atTop (Nat.card ι : ℝ))
  filter_upwards [big,hc,hd] with s hs hc hd
  have hs' := hs.1.le
  have size' : log (Nat.card (label t ι s)) ≤ s ^ (1.5 : ℝ) :=
    (size t ι hs').trans (by growth [hs,hc])
  refine ⟨size', fun k hk => ?_⟩
  have ez := zoom_lg hs.1
  refine ⟨valid .., Nat.card_pos, ?_, fun _ => ⟨?_,?_⟩, fun hs => (by cases hs), ⟨?_,?_⟩,
    fun _ => ?_, ?_, size'.trans ?_⟩
  · growth [hs,hd,ez]
  · change _ ≤ -log (blur s k)
    growth [hs,ez,log_blur_high hs' hk]
  · change -log (blur s k) ≤ _
    growth [hs,ez,log_blur_low hs' k]
  · growth unfold [body,pot] [hs]
  · growth unfold [body,pot] [hs,ez]
  · change body s * blur s k ≤ _
    growth unfold [body,pot] [hs,ez,log_blur_high hs' hk,blur_pos s k]
  · refine Msg.Peels.mono (peels t ι hs' k) ?_ ?_ ?_
    · growth unfold [body,pot,reach] [hs,hc,(t.width ι).C_pos,
        log_width_low s k,width_pos s k]
    · growth [hs,ez,log_resolution_low hs' k,resolution_pos s k]
    · growth [hs,hc,ez]
  · growth [hs,ez]

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Ink
