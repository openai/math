module

public import OAI.NumberTheory.Langlands.BuildPackets
import OAI.NumberTheory.Langlands.RS.LocalTest
import OAI.NumberTheory.Langlands.RealizationBasic
import OAI.NumberTheory.Langlands.AutLevel
import OAI.NumberTheory.Langlands.AddCharacter.IsGlobal.Annihilator
import OAI.NumberTheory.Langlands.BZ.BasicTheoryClosure
import OAI.RepresentationTheory.Langlands.NonarchAdmissibilityClosure
import OAI.RepresentationTheory.Langlands.DenseClosure
import OAI.NumberTheory.Langlands.Arch.PrincipalClosure
import OAI.NumberTheory.Langlands.MGL.MirabolicClosure
import OAI.RepresentationTheory.Langlands.GK.Closure

/-! Closure: AutoFactorization. -/

public section

namespace OAI.NumberTheory.Langlands.RS

open RepresentationTheory.Langlands

open MGL

variable (F : Type) [Field F] [NumberField F]

theorem haveLevelRegular : LevelRegular F := by
  constructor
  · intro n _ π x
    obtain ⟨m, hm, hx⟩ := π.rep.exists_level x
    exact ⟨m, hm.ne', hx⟩
  · intro n _ π r m hm
    exact r.continuous_level (Nat.pos_of_ne_zero hm)

theorem haveUniquePacket : UniquePacket F := by
  have : GK.Theory := GK.theory
  have : BZ.AllBasicTheory := BZ.basicTheory
  have : HasNonarchAdmissibility := hasNonarchAdmissibility
  have : PrincipalDense := principalDense
  have : Arch.PrincipalWh := Arch.principalWh
  intro n π
  exact whUnique π

theorem haveAutoFactorization : AutoFactorization F := by
  have : HaveMirabolic F := haveMirabolic F
  have := haveLevelRegular F
  exact autoFactorization (haveUniquePacket F) (fun _ h => h.loc_ne_one)

end OAI.NumberTheory.Langlands.RS
