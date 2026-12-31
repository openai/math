module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.TestDrive
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll

open Filter Supply Cube
open scoped Ac

variable {I D ι : Type} {M : Machine I} {s : Station I}
variable {o : Office M D} {h : Heading D ι} {B : Kite.Provider M}
variable [AddCommGroup D] {n : ℕ} {i : I}
variable {e : Edict M D ι}


/-- A firm at an edict it approves. -/
structure Stationary (e : Edict M D ι) (o : Office M D) (B : Kite.Provider M) :
    Prop extends Firm e.st o e.head B where
  app : o.Approves e.st e.st.Open e.head e.toOrders

namespace Convoys
variable (c : Convoy M D n)

abbrev J (i : I) : Type := (c.base.box i).idx

abbrev rows : Seats c.board (J c) := fun _ _ => .refl _

abbrev push (o : Office M D) (i) (u v) (e : Edge u v) (j : J c i) :=
  ((c.hop i j).walk (o.mask i) e.le).wl ((c.base.box i).term j)

lemma tracks : Tracks o c.board (rows c) := by
  intro i u v e a b ne
  exact Mat.rows_ne (p := (c.board.obj u).box i) (q := (c.board.obj v).box i)
    id (push c o i u v e) ne

lemma column_eq (j : J c i) : column (tapes o c.board) (leg (rows c) j) =
    jump (walks (c.hop i j) (o.mask i)) ((c.base.box i).term j) := by
  funext u v e
  exact Mat.rows_same (p := (c.board.obj u).box i) (q := (c.board.obj v).box i)
    id (push c o i u v e) j

lemma hop_ne (i) : Nonempty (Hop M i n) :=
  ⟨⟨tUnit _,fun _ => 0,fun _ {_ _} _ => 0⟩⟩

end Convoys


open Convoys

lemma Stationary.convoy (v : Stationary e o B)
    {c : Convoy M D n} (w : e.loom.Candidate c) :
    Vehicle e.st o e.head c.board (rows c) c.fee where
  ok u := (w.ok u).free
  tag u := by simp [Convoy.board,level]
  tracks := tracks c
  drive j := by
    obtain ⟨q,g⟩ := j.make hop_ne c.hop
    have sel : c.Selects e.st.U q := by
      filter_upwards [j.live,g] with i hi t
      exact ⟨_,(t hi).symm⟩
    have sound : ∀ᶠ i in e.st.U.f, (q i).Sound := by
      filter_upwards [sel,w.sound] with i sel s
      obtain ⟨k,d⟩ := sel
      exact d ▸ (s k).1
    obtain ⟨Y,_,_,_,f,b,p⟩ := v.app.motion _ _ (w.motion q sel)
    refine ⟨Y,_,f,p,?_⟩
    filter_upwards [g,sparks sound b] with i g s hi x
    rw [column_eq]
    rw [g hi] at s
    exact (s.jump _).jump _

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll
