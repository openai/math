module

public import OAI.NumberTheory.Langlands.CompactURep
import OAI.NumberTheory.Langlands.UOpsInduction
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.URep.URepBasic
import OAI.NumberTheory.Langlands.FRep.Char

/-!
# Character injectivity on unitary classes
-/

public section

namespace OAI.NumberTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G]

namespace URep.Class

theorem char_injective : Function.Injective (char (G := G)) := by
  intro x y h
  apply ext
  rwa [← x.semisimple.char_inj y.semisimple, char_toClass, char_toClass]

theorem char_inj (x y : Class G) : x.char = y.char ↔ x = y :=
  char_injective.eq_iff

end URep.Class

namespace UDual

theorem char_injective : Function.Injective (char (G := G)) :=
  fun _ _ h => ext (URep.Class.char_injective h)

theorem char_inj (x y : UDual G) : x.char = y.char ↔ x = y :=
  char_injective.eq_iff

theorem linearIndependent_char : LinearIndependent ℂ (char (G := G)) := by
  have : char = fun x : UDual G => x.rep.char := funext fun x => x.urep.char_rep.symm
  rw [this]
  exact FRep.linearIndependent_char _ simple (fun _ _ h e => h ((iso_iff ..).mp e))

end UDual
end OAI.NumberTheory.Langlands
