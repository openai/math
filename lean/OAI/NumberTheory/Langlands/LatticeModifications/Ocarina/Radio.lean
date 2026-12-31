module

public import OAI.NumberTheory.Langlands.ActionA.ModuleAction
public import OAI.NumberTheory.Langlands.AFBasic

/-! # Fragments of actions -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ocarina

open scoped Ac

structure Radio (C N : Ac.{0}) [Abel C] [Tensor N] where
  atKey : N → AF C C
  exact (a) : (atKey a).Exact
  tune {a b} : Mor a b → AT (atKey a) (atKey b)
  unit : AT (atKey (tUnit N)) (AF.id C)
  join (a b) : AT ((atKey a).seq (atKey b)) (atKey (a ⊗ₒ b))

end OAI.NumberTheory.Langlands.LatticeModifications.Ocarina
