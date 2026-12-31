module

public import OAI.NumberTheory.Langlands.MGL.MirabolicAPI
import OAI.NumberTheory.Langlands.MGL.Mir.MirabolicProof
import OAI.NumberTheory.Langlands.MGL.ThetaClosure
import OAI.NumberTheory.Langlands.VecHeight
import OAI.LieTheory.Langlands.HaarClosure
import OAI.NumberTheory.Langlands.AddCharacter.IsGlobal.Annihilator

/-! # Closure: HaveMirabolic -/

public section

namespace OAI.NumberTheory.Langlands.MGL

open LieTheory.Langlands

variable (F : Type) [Field F] [NumberField F]

theorem haveMirabolic : HaveMirabolic F := by
  have := haveTheta F
  have := haveUnipotentDHaar F
  apply Mir.main
  · exact fun _ => Adele.continuous_vecHeight
  · intro ψ hψ x hx
    exact hψ.annihilator fun a => by rw [mul_comm]; exact hx a

end OAI.NumberTheory.Langlands.MGL
