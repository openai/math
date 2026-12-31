module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sew
import OAI.NumberTheory.Langlands.LatticeModifications.Posture.Pen

/-!
# Entries played at other grade positions

Each entry writes from a payload. We can play it on a new pair of
grades. It agrees with ordinary evaluation in suitable postures,
and with evaluation after right-whiskering by a text.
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

/-- Plain posture, allowing a grade equality. -/
@[instance_reducible]
def blunt (e : g = x.g) : Posture x g x.aux :=
  ⟨e,.refl _⟩

/-- Posture attaching a text to the right. -/
@[instance_reducible]
def trail (e : x.g + h = k) : Posture (x.mul (stub N h)) k x.aux :=
  ((refl x).mul (refl _) e).via (tRUnit _).symm

end Posture

namespace Ent

open Posture

variable (t : Ent R A x y)

def payload : Mor (F x.aux) (F (R.v (y.g-x.g) ⊗ₒ y.aux)) :=
  (writes_some t).choose

theorem inscribed : (refl x).Writes (refl y) t.payload t :=
  (writes_some t).choose_spec

open Classical in
def port (a b : G) :
    Mor (F (R.v a ⊗ₒ x.aux)) (F (R.v b ⊗ₒ y.aux)) :=
  if e : a + (y.g-x.g) = b then Payload.act A t.payload (R.mul e) else 0

variable {a b : G}

theorem port_act (e : a + (y.g-x.g) = b) :
    t.port a b = Payload.act A t.payload (R.mul e) := by
  rw [port,dite_eq_left e]

theorem port_blunt (e : a = x.g) (e' : b = y.g) :
    t.port a b = (blunt e).read (blunt e') t := by
  subst a b
  exact (t.port_act _).trans t.inscribed.read.symm

theorem port_trail (e : x.g+h = a) (e' : y.g+h = b) :
    t.port a b = (trail e).read (trail e') (t.wr (stub N h)) := by
  have w : (trail e).Writes (trail e') t.payload (t.wr (stub N h)) := by
    rw [← Payload.wr_lone (A:=A) t.payload]
    exact (t.inscribed.wr (refl (stub N h)) e e').via _ _
  exact (t.port_act _).trans w.read.symm

theorem port_shift (e : x.g+h = a) (e' : y.g+h = b) :
    ∃ p : a + (y.g-x.g) = b, t.port a b = Payload.act A t.payload (R.mul p) := by
  refine ⟨?_, t.port_act _⟩
  rw [← e, add_right_comm, add_sub_cancel, e']

end Ent

end OAI.NumberTheory.Langlands.LatticeModifications
