module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.HarmonicHeight
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Consequences
import OAI.NumberTheory.Langlands.Harmonic.RingMass

/-!
# Supplying scalar mass and all-tests inputs
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ED Wave HeckeLFunctions

variable [Division] [HaveHeightSpectrum] [HaveHarmonic]
    {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid]

theorem hasLine :
    ∃ v : T.heightRep, v ≠ 0 ∧ ∀ z, ∃ c : ℂ, T.heightRep.ρ z v = c • v := by
  obtain ⟨t, ht⟩ := T.harmonic.ring_mass.2.2.nonempty
  let V := T.heightRep
  let L := V.flow.lineSpace 0 t
  let : Nontrivial L := Module.nontrivial_of_finrank_pos (R := ℂ) ht
  obtain ⟨v, hv⟩ := exists_ne (0 : L)
  refine ⟨v.1.1, fun e => hv (Subtype.ext (Subtype.ext e)), fun z => ?_⟩
  have h := V.flow_eq z⁻¹ v.1
  rw [inv_inv, V.flow.mem_exponent.mp v.2] at h
  exact ⟨_, h.symm⟩

theorem heightAllTests [TraceAPI] : AllTests T.heightRep := by
  exact TraceAPI.allTests _

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
