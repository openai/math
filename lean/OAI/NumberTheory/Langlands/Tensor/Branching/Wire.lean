module

public import OAI.NumberTheory.Langlands.Tensor.Diag
public import OAI.NumberTheory.Langlands.Tensor.Test.Relabel

/-! Binary wires -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Branching

open Classical Finset

variable {X Y K : Type} [Field K] (x y : X)

def wireFmt : Format X Bool := .diag {x,y} (insert_nonempty _ _)

def wire : Test X K := Test.mk (wireFmt x y) (fun _ => 1)

theorem wire_ne_zero : wire x y ≠ (0 : Test X K) :=
  fun h => one_ne_zero (congrFun (Test.mk_eq_zero.mp h) false)

theorem price_wire {p : Price X K} {τ} (hp : p.Law τ) (h : τ.side = 0) :
    p (wire x y) = ↑(p.gap τ x y * Real.log 2) := by
  rw [Price.gap_def]
  simpa [wire,wireFmt,h,Price.eval] using hp.diag_bit {x,y} (insert_nonempty _ _)

theorem map_wireFmt (f : X → Y) :
    (wireFmt x y).map f = wireFmt (f x) (f y) := by
  ext; simp [wireFmt,Format.map_eqAt]; grind

theorem relabel_wire (f : X → Y) :
    Test.relabel f (wire x y : Test X K) = wire (f x) (f y) := by
  rw [wire,Test.relabel_mk,map_wireFmt]; rfl

end OAI.NumberTheory.Langlands.Tensor.Branching
