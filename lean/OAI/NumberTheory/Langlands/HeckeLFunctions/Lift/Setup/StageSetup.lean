module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Stages

/-! A good setup has the stage comparison. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup

open CategoryTheory FundamentalCurve Sites Forms Filter

variable {k : Type} [Field k] {D : Display k}
    {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P] {U : Setup D P} [U.Good]
    {X : D.Test} {s : U.ord.S}

abbrev stages (U : Setup D P) [U.Good] (X : D.Test) : (U.dec X).Stages where
  S := U.ord.S
  patch s := (U.ord.patch s).on X
  anti _ _ h := U.ord.patch_anti h X
  small s := by
    obtain ⟨g,h,k⟩ := Good.gates.del s X
    exact ⟨g,by rw [Good.denom]; exact h, k⟩
  large g h := by
    rw [Good.denom, Orders.mem_denom] at h
    exact h.exists_support

lemma stages_toMer : (U.stages X).toMer s = U.toMer s X := rfl

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup
