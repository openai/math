module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tabulate
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Program.Test
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Read
public import OAI.NumberTheory.Langlands.AcToCategory

/-!
# Reading packet tables
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open _root_.CategoryTheory DG

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι} {h : Heading D ι}
variable {x : Context M D}

namespace Reader
variable {r : Reader M D}

@[instance_reducible]
def page {d} (p : r.Proper e x d) : e.program.test.Reading r.heart.C where
  dom := d
  eval := {
    obj a := r.see e x a.val
    map f := r.view e x f
    map_id a := p.id a.val a.ok
    map_comp {a b c} f g := p.comp f g a.ok b.ok c.ok }
  add := ⟨fun {a b} f g => p.add f g a.ok b.ok⟩

end Reader

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
