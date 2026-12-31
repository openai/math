module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Foundation

/-!
# Slot foundation fragment

Does not depend on station `starts`. In particular can be used at
a slot restriction even when `starts` asks for full-face resources.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen
open PIT Supply

variable {I : Type} {M : Machine I}

structure Mantle (s : Station I) (p : Lamps M) : Prop where
  stock : WellStocked s.U s.K s.F
  furnished : ∀ i, Furnished (p i)
  positive : ∃ vol, Positive s.U s.K s.F s.s M.book (fun i => (p i).cost) vol

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
