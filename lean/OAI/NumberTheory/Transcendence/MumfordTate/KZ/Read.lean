module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Codec
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.EffPoly
public import OAI.NumberTheory.Transcendence.Eff.External

/-!
# Reading external period format
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.KZ.Relations

open Set Filter Topology

open Geo Effective

class ReadArith : Prop where
  real : Can (INPUT x : realAlg, esaC (algebraMap realAlg ℝ x))
  ops : Can (enumField realAlg)
  complex : Can (ALL z : ℂ, exactC z ⟶ₑ esaC z)

variable [ESATheory] [ReadArith]

theorem assemblyStepKZAPI : KZAPI := kzAPI_from_exact ReadArith.complex

attribute [local effect] ReadArith.real ReadArith.ops

set_option synthInstance.maxSize 1000

@[local effect] lemma total : Can (INPUT p, esa (decodeReal p).total) := by
  classical
  eff_intro p
  unfold Presentation.total Presentation.integrand decodeReal
  simp only [Presentation.domain]
  esa_eff

@[local effect] lemma value : Can (INPUT p, ALL _ : (decodeReal p).Valid, kz (decodeReal p).value) := by
  eff_intro p hp
  rw [← (decodeReal p).integral_total]
  eff_apply kz.real
  · exact ((decodeReal p).valid_total.mp hp).2
  · eff
  · eff

variable [Rect.PolyAPI]

omit [ESATheory] [Rect.PolyAPI] in
@[local effect] lemma denom : Eff (fun p => (decodeReal p).denominator) := by
  simp only [decodeReal]
  eff

@[local effect] lemma decValid : Eff (fun p => (decodeReal p).Valid) := by
  simp only [Presentation.valid_total]
  eff [Rect.dec_integrable]

theorem assemblyStepRead : KZRead where
  read := by
    eff_intro p
    unfold period
    eff_cases h : (decodeReal p.1).Valid ∧ (decodeReal p.2).Valid
    · eff
    · rw [ite_eq_left h]
      eff_have := value p.1 h.1
      · eff
      eff_have := value p.2 h.2
      · eff
      eff_obtain w hw := kz.lift ⟨(decodeReal p.1).value, (decodeReal p.2).value⟩
      · rw [Complex.mk_eq_add_mul_I]
        eff
      eff_use some w
      · eff
      · simp [hw]
    · rw [ite_eq_right h]
      eff_use none
      · eff
      · rfl

end OAI.NumberTheory.Transcendence.KZ.Relations
