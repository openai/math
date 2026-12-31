module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Watch
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Merge

/-! Watching a slot: a synchronized lease of the other slot extends the swell. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Supply

variable {I : Type} {M : Machine I} {X Y s : Station I} {g : X.Fork Y s}
variable {mx my m : I → Marker} {x y : Qty} {u v : I → Qty}
variable {a b : Batch M.N} {c d : ℝ}

lemma Swell.graft (hx : Swell M X x a u mx c)
    (hy : Swell M Y y b v my d) (e : g.Sync mx my m) :
    Swell M s (x+y) (a.mul b) (u+v) m (c*d) :=
  ⟨e.marked_pair hx.marked hy.marked (), g.graft.white_add hx.white hy.white,
    e.hasMass hx.mass hy.mass⟩

def twin (r : Bool) (v u : I → Qty) :=
  match r with
  | true => u+v
  | false => v+u

lemma Swell.twin (hx : Swell M X x a u mx c)
    (hy : Swell M Y y b v my d) (e : g.Sync mx my m) (r : Bool) :
    Swell M s ((Watch.pair r y b).width x) ((Watch.pair r y b).box a)
      (twin r v u) m (c*d) := by
  cases r
  · rw [mul_comm]
    exact hy.graft hx e.symm
  exact hx.graft hy e

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
