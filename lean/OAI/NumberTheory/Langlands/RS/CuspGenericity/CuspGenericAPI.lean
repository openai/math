module

public import OAI.NumberTheory.Langlands.AutDefs
public import OAI.NumberTheory.Langlands.RSGeneric

/-! Interface: local genericity of unitary cuspidal representations. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.RS

class CuspGenericity (F : Type) [Field F] [NumberField F] : Prop where
  generic {n : ℕ} (hn : 0 < n) (π : UCusp F n) : π.loc.Generic

end OAI.NumberTheory.Langlands.RS
