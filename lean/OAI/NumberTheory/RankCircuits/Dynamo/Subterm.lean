module
public import OAI.NumberTheory.RankCircuits.Dynamo.Wiring

/-!
A forward execution restricts to a subterm. Wiring identities needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Spec

namespace Term

structure Restriction (x y : Term) (s : ℝ) (f : Site → Site) : Prop where
  on (v) : y.On (f v) ↔ x.On v
  props (v) : x.On v →
    y.mode (f v) = x.mode v ∧
    y.offset (f v) = s + x.offset v ∧
    y.dist 0 (f v) = x.dist 0 v ∧
    y.prev (f v) = f (x.prev v) ∧
    y.next (f v) = f (x.next v)

open scoped Classical

def push (b : Bool) (v : Site) : Site :=
  if v = inlet then inlet else ⟨b :: v.key, v.j⟩

variable {x y : Term}

private theorem dist_eq {u v : Site}
    (l : y.left u = x.left v) (r : y.right u = x.right v) :
    y.dist 0 u = x.dist 0 v := by
  simp only [dist,mass,l,r,zero_mul]

theorem shift_restrict (x : Term) (s : ℝ) : x.Restriction (x.shift s) s id :=
  ⟨fun _ => Iff.rfl, fun _ _ => ⟨rfl,rfl,dist_eq rfl rfl,rfl,rfl⟩⟩

structure Branch (x y : Term) (b : Bool) : Prop where
  live (a) : y.live (b :: a) ↔ x.live a
  gate (a) : y.gate (b :: a) = x.gate a


theorem fork_branches (g : Gate) (x y : Term) :
    x.Branch (fork g x y) false ∧ y.Branch (fork g x y) true :=
  ⟨⟨fun _ => Iff.rfl,fun _ => rfl⟩,⟨fun _ => Iff.rfl,fun _ => rfl⟩⟩

namespace Branch

variable {b : Bool}

private theorem endpt_eq (h : x.Branch y b) (a c) :
    y.endpt (b :: a) c = push b (x.endpt a c) := by
  simp only [endpt,h.gate]
  split
  · simp [push]
  · simp [output,h.gate,push,inlet]

private theorem arc_eq (h : x.Branch y b) (a j) :
    y.arc (b :: a) j = push b (x.arc a j) := by
  simp only [arc,h.gate]
  split
  · exact h.endpt_eq ..
  split
  · exact h.endpt_eq ..
  · simp [push,inlet, *]

theorem restrict (h : x.Branch y b) : x.Restriction y 0 (push b) := by
  constructor
  · intro v
    by_cases eq : v = inlet
    · simp [eq,push,inlet_off]
    · simp [push,eq,On,h.live,h.gate]
  intro v vOn
  have ne : v ≠ inlet := by rintro rfl; exact x.inlet_off vOn
  rw [show push b v = ⟨b :: v.key, v.j⟩ from ite_eq_right ne]
  simp only [mode,offset,prev,next,h.gate,h.arc_eq,zero_add,true_and,and_true]
  apply dist_eq
  · simp [left,h.gate]
  · simp [right,h.gate]


theorem input (h : x.Branch y b) (hy : (y.gate []).mode ≠ .ignite)
    (hx : x.On x.terminal) :
    y.endpt [] b = push b x.terminal := by
  have ne : x.terminal ≠ inlet := fun eq => x.inlet_off (eq ▸ hx)
  rw [endpt,ite_eq_right hy,push,ite_eq_right ne]
  simp [terminal,output,h.gate]

end Branch

def along (e : Term) := e.arc []

theorem along_ends {B D w C} (yok : y.OK B w D C) :
    y.along 0 = y.endpt [] false ∧ y.along (y.gate []).k = y.endpt [] true := by
  have p := yok.gate yok.root
  simp [along,arc,Nat.ne_zero_of_lt p.hi]

namespace OK

variable {e : Term} {B D w C} (h : e.OK B w D C)
include h

theorem center : e.along (e.gate []).mid = e.terminal := by
  have p := h.gate h.root
  have mp : (e.gate []).mid ≠ 0 := Nat.ne_zero_of_lt p.lo
  rw [along,arc,ite_eq_right mp,ite_eq_right p.hi.ne]
  rfl


theorem knot (w0 : 0 < w) {g} (root : e.gate [] = g)
    (j) (lo : 1 ≤ j) (hi : j < g.k) :
    e.On (e.along j) ∧
    e.mode (e.along j) = g.mode ∧ e.offset (e.along j) = g.offset j ∧
    e.prev (e.along j) = e.along (j-1) ∧
    e.next (e.along j) = e.along (j+1) ∧
    (e.dist 0 (e.along j)).b = g.edge j / (g.edge (j-1)+g.edge j) := by
  subst g
  rw [show e.along j = ⟨[],j⟩ by rw [along,arc,ite_eq_right (by omega),ite_eq_right hi.ne]]
  have t : e.On ⟨[],j⟩ := ⟨h.root,lo,hi⟩
  refine ⟨t,rfl,rfl,rfl,rfl,?_⟩
  have m := w0.trans_le (h.mass_bounds t w0 (r:=0) le_rfl).1
  simpa only [mass,left,right,zero_mul,add_zero] using
    (eq_div_iff m.ne').mpr (h.proportions t w0 le_rfl).2.1

end OK
end Term
end OAI.NumberTheory.RankCircuits.Dynamo.Spec
