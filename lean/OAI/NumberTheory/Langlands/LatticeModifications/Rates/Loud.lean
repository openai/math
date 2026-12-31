module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Sound
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Ink.InkRipe
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Big
import OAI.Analysis.Langlands.Growth.Tactic

/-! Enough bandwidth also on heated messages. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates
open Real Compression Filter

private lemma inkRange (t : Tuner) (ι : Type) [Fintype ι] [Nonempty ι] :
    InkRange t ι := by
  have hp := (t.width ι).C_pos
  refine ⟨(100*((t.width ι).C+1))⁻¹, by positivity, ?_⟩
  filter_upwards [big, tendsto_log_atTop.eventually (eventually_ge_atTop (t.width ι).C),
    Ink.prepared t ι] with s hs hc h k hk
  have hs' := hs.1.le
  have ez := Ink.zoom_lg hs.1
  have hw := Ink.width_pos s k
  have ha := Ink.log_width_high hs' hk
  refine { h.2 k hk with k_ok := ⟨?_, ?_⟩, separation := ?_, peels := ?_ }
  · growth [hs, hp, hc, hw, Ink.log_width_low s k]
  · growth [hs, hp, ez, hw, ha]
  · intro i
    change _ * Ink.blur s k ≤ _
    growth [hs, hp, ez, hw, ha, Ink.log_blur_high hs' hk, Ink.blur_pos s k]
  · refine Msg.Peels.mono (Ink.peels t ι hs' k) ?_ ?_ ?_
    · unfold Ink.reach
      field_simp
      simp
    · growth [hs, ez, Ink.log_resolution_low hs' k, Ink.resolution_pos s k]
    · growth [hs, hc, ez]

public theorem exists_sound [FatAPI] [ShellAPI]
    {F : Type} [Field F] [NumberField F] (S : FieldSetup F) (t : Tuner) :
    ∃ L, Sound S t L :=
  sound S t (fun _ => inkRange _ _)

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
