module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Rig
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.QuakeScene

/-!
# A neutral station side, without alignment
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope


open MGL Tags.String Tori

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}


structure Mast (l : S.Scope p) where
  shape : S.QuakeShape
  side : Bool
  neutral : Neutral l.perm (shape.arr side).profile.word

abbrev Rig.mast (a : l.Rig) : l.Mast :=
  ⟨a.shape,a.side,a.neutral⟩

namespace Mast

variable (a : l.Mast)

abbrev cue (z : S.Timbre p) : l.Quake := ⟨a.shape,z⟩
abbrev String (z) := (a.cue z).String a.side
abbrev arr := a.shape.arr a.side
abbrev profile := a.arr.profile
abbrev scene (z) := (a.cue z).scene a.side a.neutral
abbrev U (z) := AutoSpace S.n F → a.String z → ℝ

end Mast

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
