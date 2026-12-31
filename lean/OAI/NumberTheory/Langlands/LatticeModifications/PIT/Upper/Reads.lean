module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reader.Page
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Reading.ReadsCube
public import OAI.NumberTheory.Langlands.Cube.LayerEff

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits DG Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}


open cpx

variable {x : Context M D} {n : ℕ} {X : Board M D n}
variable {d : e.Packet → Prop} {r : Reader M D}

/-- A running cube is clear under the reader iff the corresponding
diagram of the packet reading has acyclic total. -/
theorem page_runs (p : r.Proper e x d) (g : e.program.Runs X)
    (w : ∀ v, d (g.cube.obj v)) :
    r.Exact (X.wl x.sheet) ↔ Acyclic (tot ((Reader.page p).diagram g.cube w)) := by
  let Y := (Reader.page p).diagram g.cube w
  rw [acyclic_tot_iff]
  have e' : cellEdge Y =
      fun v u h => r.map _ _ ((X.wl x.sheet).map h.le) := by
    funext v u h
    exact p.arrow (w v) (w u) (g.go h.le)
  rw [e']
  rfl

theorem exact_of_null (p : r.Proper e x d) (read : (Reader.page p).Valid)
    (g : e.program.Runs X) (w : ∀ v, d (g.cube.obj v))
    (a : e.program.test.null (tot g.cube)) :
    r.Exact (X.wl x.sheet) := by
  erw [page_runs p g w, ← Test.Reading.apply_tot]
  exact read _ a _

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
