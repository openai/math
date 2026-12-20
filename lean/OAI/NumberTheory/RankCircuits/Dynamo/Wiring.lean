module
public import OAI.NumberTheory.RankCircuits.Dynamo.Gate

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Spec

@[ext] structure Site where
  key : List Bool
  j : ℕ

namespace Term

variable (e : Term)

def inlet : Site := ⟨[],0⟩

def output (a : List Bool) : Site := ⟨a, (e.gate a).mid⟩

def terminal : Site := e.output []

def On (v : Site) :=
  e.live v.key ∧ 1 ≤ v.j ∧ v.j < (e.gate v.key).k

theorem inlet_off : ¬ e.On inlet := by simp [On,inlet]

def mode (v : Site) := (e.gate v.key).mode

def offset (v : Site) := (e.gate v.key).offset v.j

/-- Governor of an arc: the endpoints are outputs of children (or inlet). -/
def endpt (a : List Bool) (b : Bool) : Site :=
  if (e.gate a).mode = .ignite then inlet else e.output (a ++ [b])

def arc (a : List Bool) (j : ℕ) : Site :=
  if j = 0 then e.endpt a false else if j = (e.gate a).k then e.endpt a true else ⟨a,j⟩

def prev (v : Site) : Site := e.arc v.key (v.j-1)
def next (v : Site) : Site := e.arc v.key (v.j+1)

def left (v : Site) := (e.gate v.key).edge (v.j-1)
def right (v : Site) := (e.gate v.key).edge v.j


def head (a : List Bool) : Site := ⟨a, 1⟩
def tail (a : List Bool) : Site := ⟨a, (e.gate a).k - 1⟩

open scoped Classical

/-- A gate's output is connected back downstream to the point consuming it,
with the same native conductance times attenuation. If no such edge, use
self with weight 0. -/
def returnEdge (v : Site) : Site × ℝ :=
  let a := v.key.dropLast
  if v = e.output (a ++ [false]) then (head a, e.left (head a))
  else if v = e.output (a ++ [true]) then (e.tail a, e.right (e.tail a))
  else (v,0)

def back (v : Site) := (e.returnEdge v).1
def feed (v : Site) := (e.returnEdge v).2

/-- r=0 unperturbed, r≪1 perturbed. -/
def mass (r : ℝ) (v : Site) := e.left v + e.right v + r * e.feed v

/-- Mass including scale. -/
def weight (r : ℝ) (D : ℕ) (v : Site) := r ^ (D - v.key.length) * e.mass r v

def dist (r : ℝ) (v : Site) : Distribution :=
  let x := e.left v / e.mass r v
  let y := e.right v / e.mass r v
  let z := r * e.feed v / e.mass r v
  if h : 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x+y+z = 1 then ⟨x,y,z,h⟩
  else ⟨1,0,0,by norm_num⟩


variable {e} {B D : ℕ} {w C : ℝ} {a : List Bool} {v : Site}

namespace OK

variable (h : e.OK B w D C)
include h

theorem output_on (l : e.live a) : e.On (e.output a) :=
  ⟨l, (h.gate l).lo, (h.gate l).hi⟩

theorem terminal_on : e.On e.terminal := h.output_on h.root

theorem endpoints_on (l : e.live a) : e.On (head a) ∧ e.On (e.tail a) := by
  have := (h.gate l).lo.trans_lt (h.gate l).hi
  simp only [On,head,tail]
  exact ⟨⟨l,le_rfl,this⟩,l,by omega,by omega⟩

theorem bounds (t : e.On v) :
    w ≤ e.right v ∧ e.right v ≤ e.left v ∧ e.left v ≤ 1 ∧ |e.offset v| ≤ C :=
  (h.gate t.1).bounds _ t.2.1 t.2.2

theorem endpt_on (l : e.live a) (n : (e.gate a).mode ≠ .ignite) (b) :
    e.On (e.endpt a b) := by
  rw [endpt, ite_eq_right n]
  exact h.output_on ((h.child _ _).mpr ⟨l,n⟩)


theorem arc_on (l : e.live a) (n : (e.gate a).mode ≠ .ignite)
    {j} (r : j ≤ (e.gate a).k) : e.On (e.arc a j) := by
  unfold arc
  split
  · exact h.endpt_on l n _
  split
  · exact h.endpt_on l n _
  · simp only [On]; exact ⟨l,by omega,by omega⟩

theorem ignite (t : e.On v) (m : e.mode v = .ignite) :
    e.prev v = inlet ∧ e.next v = inlet := by
  have k := (h.gate t.1).leaf m
  have := t.2
  have : v.j = 1 := by omega
  unfold mode at m
  simp [prev,next,arc,this,k,endpt,m]

theorem arcs (t : e.On v) (m : e.mode v ≠ .ignite) :
    e.On (e.prev v) ∧ e.On (e.next v) :=
  ⟨h.arc_on t.1 m ((Nat.sub_le ..).trans t.2.2.le), h.arc_on t.1 m t.2.2⟩


theorem feedback (t : e.On v) (w0 : 0 < w) :
    e.On (e.back v) ∧ 0 ≤ e.feed v ∧ e.feed v ≤ 1 := by
  unfold back feed returnEdge
  set a := v.key.dropLast
  have up b (hb : v = e.output (a ++ [b])) : e.live a := by
    have l := t.1
    rw [hb] at l
    exact ((h.child _ _).mp l).1
  dsimp only
  split
  · rename_i he
    have l := (h.endpoints_on (up _ he)).1
    exact ⟨l, w0.le.trans ((h.bounds l).1.trans (h.bounds l).2.1), (h.bounds l).2.2.1⟩
  split
  · rename_i he
    have l := (h.endpoints_on (up _ he)).2
    exact ⟨l, w0.le.trans (h.bounds l).1, (h.bounds l).2.1.trans (h.bounds l).2.2.1⟩
  · exact ⟨t,le_rfl,zero_le_one⟩

theorem mass_bounds (t : e.On v) (w0 : 0 < w) {r} (r0 : 0 ≤ r) :
    w ≤ e.mass r v ∧ e.mass r v ≤ 2 + r := by
  unfold mass
  obtain ⟨a,b,c,_⟩ := h.bounds t
  obtain ⟨_,d,f⟩ := h.feedback t w0
  constructor <;> cash


theorem proportions (t : e.On v) (w0 : 0 < w) {r} (r0 : 0 ≤ r) :
    (e.dist r v).a * e.mass r v = e.left v ∧
    (e.dist r v).b * e.mass r v = e.right v ∧
    (e.dist r v).c * e.mass r v = r * e.feed v := by
  obtain ⟨a,b,_,_⟩ := h.bounds t
  obtain ⟨_,f,_⟩ := h.feedback t w0
  have m := w0.trans_le (h.mass_bounds t w0 r0).1
  dsimp only [dist]
  rw [dite_eq_left]
  · exact ⟨div_mul_cancel₀ _ m.ne',div_mul_cancel₀ _ m.ne',div_mul_cancel₀ _ m.ne'⟩
  rw [← add_div, ← add_div]
  exact ⟨div_nonneg (w0.le.trans (a.trans b)) m.le,
    div_nonneg (w0.le.trans a) m.le,
    div_nonneg (mul_nonneg r0 f) m.le, div_self m.ne'⟩

theorem forward (t : e.On v) (w0 : 0 < w) :
    (e.dist 0 v).c = 0 ∧ (e.dist 0 v).b ≤ (e.dist 0 v).a := by
  obtain ⟨a,b,c⟩ := h.proportions t w0 (r:=0) le_rfl
  have := w0.trans_le (h.mass_bounds t w0 (r:=0) le_rfl).1
  constructor <;> cash [(h.bounds t).2.1]

end OK
end Term
end OAI.NumberTheory.RankCircuits.Dynamo.Spec
