module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Robustness
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.PolynomialTranslates
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Realization
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Decoding

/-!
# Horizontal packets for unbounded-degree finite obstruction

Putting together orbit, interpolation and decoding.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket

open Filter

/-- Strong packet families with robust decoding. -/
public theorem robustPacketExistence : RobustPacketExistence := by
  intro d s _ _ B _ a ha ha'
  filter_upwards [eventually_ge_atTop (d^3)] with q hq
  have h (p : ℕ) [Fact p.Prime] :
      ∃ P : OAI.NumberTheory.ABC.Decoder.Packet (Reduct d s p) p, Supports B P a q ∧ Robust P a q := by
    obtain ⟨o⟩ := NormalForm.nonempty_orbit p B
    obtain ⟨fr, hfr⟩ := frame_realize o q a hq ha ha'
    exact ⟨_, hfr, fr.robust ha.le (ha'.trans (by norm_num))⟩
  exact ⟨fun p _ => (h p).choose, fun p _ => (h p).choose_spec.1, fun p _ => (h p).choose_spec.2⟩

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
