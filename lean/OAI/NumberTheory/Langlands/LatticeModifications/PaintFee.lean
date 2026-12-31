module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sew
import OAI.NumberTheory.Langlands.LatticeModifications.PaintSwap
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.Active.ActiveMore

/-!
# Fee interchange
Can slide a fee past an arbitrary payload when arrows commute.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {N C : Ac.{0}} [Tensor N] {G : Type} [AddCommGroup G]
variable {R : Graded N G} {F : AF N C} {A : Active F}
variable {X Y Z : N} {g h k : G}
variable {x y z : Atom N G} {p q r : Pkt N G}

namespace Posture

variable {u : G}

private theorem comm_regrade (c : Car R A g X Y) (e : g = h) {U V : N} {q : Mor (F U) (F V)}
    (l : A.Commute c.arr q) : A.Commute (c.regrade e).arr q := by subst h; exact l

theorem comm_write (a : Posture x g X) (b : Posture y k Y) (e : g + h = k)
    {U V : N} {q : Mor (F U) (F V)} {f : Mor (F X) (F (R.v h ⊗ₒ Y))}
    (l : A.Commute f q) : A.Commute (write R A a b f e).arr q := by
  apply comm_regrade
  exact .seq_left (.passive_left ..) (l.seq_left (.passive_left ..))

theorem Writes.fee
    (a : Posture x g X) {v : Mor (F (tUnit N)) (F (R.v h))}
    {t : Ent R A (stub N k) (stub N u)}
    (w : (refl _).Writes (refl _) (Payload.carry A v (tUnit N)) t)
    {d d' : G} (e : k + g = d) (e' : u + g = d') :
    (a.baste e).Writes (a.baste e') (Payload.carry A v X) (t.wr x) := by
  have w' := w.wr a e e'
  erw [Payload.wr_carry] at w'
  have l := w'.via (tBraid ..) (tBraid ..)
  erw [Payload.via_carry] at l
  have u := l.via (tRUnit _).symm (tRUnit _).symm
  erw [Payload.via_carry] at u
  exact u

end Posture

open Posture in
theorem Payload.fee_swap
    {v : Mor (F (tUnit N)) (F (R.v g))} {f : Mor (F X) (F (R.v h ⊗ₒ Y))}
    (l : A.Commute v f) {a b c d : G}
    (e : a + g = b) (n : b + h = d) (m : a + h = c) (r : c + g = d) :
    act A (carry A v X) (R.mul e) ≫ₐ act A f (R.mul n) =
      act A f (R.mul m) ≫ₐ act A (carry A v Y) (R.mul r) := by
  let x := refl (stub N a)
  let y := refl (stub N b)
  let i := refl (G:=G) (N:=N) ⟨0,X⟩
  let j := refl (G:=G) (N:=N) ⟨h,Y⟩
  let s := write R A x y (carry A v (tUnit N)) e
  let t := write R A i j f (zero_add h)
  have ws : x.Writes y (carry A v (tUnit N)) s := ⟨_,rfl⟩
  have wt : i.Writes j f t := ⟨_,rfl⟩
  have st : A.Commute s.arr t.arr :=
    comm_write _ _ _ (comm_write _ _ _
      (Active.Commute.symm (.seq_left (.passive_left ..) (l.wr_left _)))).symm
  rw [← (ws.fee i (add_zero a) (add_zero b)).read,
    ← (ws.fee j m n).read, ← (wt.baste (add_zero a) m).read,
    ← (wt.baste (add_zero b) n).read, ← read_seq, ← read_seq, Ent.interchange s t st]

end OAI.NumberTheory.Langlands.LatticeModifications
