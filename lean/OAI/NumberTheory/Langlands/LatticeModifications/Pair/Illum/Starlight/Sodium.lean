module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Starlight.Fuel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Salt

/-!
# Annual salt of a constant passive era
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Starlight

open ArithmeticShtukas.Galley

variable (f : Starlight)

/-- Restriction of Starlight's annual inventory. -/
@[instance_reducible]
def salt : Salt f.K f.T where
  H := f.H
  W := f.W
  scales := f.scale
  N := f.t.Expansion
  qlin := f.t.qLinear_expansion
  t := f.t.contract
  wire := f.t.expand
  surj := fun Y => ⟨Y,rfl⟩
  snd := f.tight.sound_contract
  pre := f.tight.prepared_contract

lemma salt_armor : f.salt.armor = f.tight.armor := rfl

variable [Serre.Available.{0}]
variable {I : Type} {U : UFrame I}

/-- Era inventory for a specified stock step. -/
@[instance_reducible]
def brine (s : Stock.Step U (fun _ => f.W) (fun _ => f.scale)) : Brine f.K f.T U where
  salt _ := f.salt
  step := s

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Starlight
