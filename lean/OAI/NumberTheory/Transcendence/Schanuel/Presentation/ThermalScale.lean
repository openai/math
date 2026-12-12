module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Parameters
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso

/-!
# Temperature and growth scales
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

variable {ι : Type}

/-- Temperature and growth scales of a presentation. -/
abbrev Env.thermalScale (W : Env ι) : ThermalScale ι where
  U := W.U
  temp := W.t
  eps := W.eps
  eps_pos := W.eps_pos
  eps_lim := W.eps_zero
  temp_le := W.t_le
  temp_pos := W.t_pos

instance : CoeOut (Env ι) (ThermalScale ι) := ⟨Env.thermalScale⟩
