module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Expr
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.CodecDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.A.KZScope

/-!
# Codec on external period-field expressions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective


open KZ KZ.Relations
open scoped KZScope

set_option synthInstance.maxSize 1000

/-- Lower-level codec input, computable without equality decision. -/
class KZRead : Prop where
  read : Can (INPUT p, FIND y : Option periodRing, y.map Subtype.val = period p)

variable [KZRead] [KZPI]

@[effect] lemma eff_period : Eff period := by
  eff_intro p
  eff_obtain y hy := KZRead.read p
  · eff
  rw [← hy]
  eff

@[effect] lemma eff_decodePF : Eff decodePF := by
  unfold decodePF
  eff

theorem assemblyStepKZCodec (cov : Coverage) (pf : PFCoverage) : KZCodec where
  readPeriod := KZRead.read
  writePeriod := by
    eff_intro z
    eff_search
    · exact (cov.2.2.2.2 _).mp z.property
    · eff
    · eff
  writePF := by
    eff_intro z
    eff_search
    · exact (pf _).mp z.property
    · eff
    · eff
  readPF := by
    eff_intro p
    eff_search
    · cases h : decodePF p with
      | none => exact ⟨none, rfl⟩
      | some z => exact ⟨some ⟨z, (pf z).mpr ⟨p, h⟩⟩, rfl⟩
    · eff [KZPI.ops]
    · eff

end OAI.NumberTheory.Transcendence.Effective
