module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Word
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterRise

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits Supply Cube

variable {I D ι : Type} {M : Machine I}
variable {e : Edict M D ι}


/-- Word realization and normal stamp. -/
structure Reserves (e : Edict M D ι) : Prop where
  fresh (z) (A) : Own e A → ∃ s : Word e, Away e.st s.text A ∧ e.head.lab s.tag = z
  normal : ∃ t : Stamp M, t.Normal e.st

lemma Reserves.word (o : Reserves e) (z) : ∃ s : Word e, e.head.lab s.tag = z :=
  let ⟨s,_,d⟩ := o.fresh z _ .empty
  ⟨s,d⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
