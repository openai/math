module

public import OAI.NumberTheory.Langlands.BT.Dimmer

/-!
# Left-hand lattice embedding for dimming

For `Sight`. The Ark estimate through dimming allows
a further embedding of the left-hand lattice to the one with the Ark.
We assume it preserves gaps and commutes with shifts; therefore a
lattice embedding. (No distinguished origins needed.)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Rack

variable {X Y Z : Type*} [Lattice X] [Ranked X] [BT X]
  [Lattice Y] [Ranked Y] [BT Y]
  [Lattice Z] [Ranked Z] [BT Z]

structure LeftEmb (j : Y → X) : Prop where
  gaps (x y : Y) : gap (j x) (j y) = gap x y
  shifts (x : Y) (t : ℝ) : j (shift x t) = shift (j x) t

namespace LeftEmb

variable {j : Y → X} (hj : LeftEmb j)
include hj

theorem mono : Monotone j := by
  intro x y h
  rwa [← gap_eq_zero, hj.gaps, gap_eq_zero]

theorem map_sup (x y : Y) : j (x ⊔ y) = j x ⊔ j y := by
  symm
  apply eq_of_le_of_rk_ge (sup_le (hj.mono le_sup_left) (hj.mono le_sup_right))
  have e : gap (j (x ⊔ y)) (j y) = gap (j x) (j y) := by
    rw [hj.gaps, hj.gaps, gap_eq, gap_eq, sup_assoc, sup_idem]
  rw [gap_eq, gap_eq, sup_eq_left.mpr (hj.mono le_sup_right)] at e
  exact (sub_left_inj.mp e).le

theorem map_inf (x y : Y) : j (x ⊓ y) = j x ⊓ j y := by
  apply eq_of_le_of_rk_ge (le_inf (hj.mono inf_le_left) (hj.mono inf_le_right))
  have e : gap (j x) (j (x ⊓ y)) = gap (j x) (j y) := by
    rw [hj.gaps, hj.gaps, gap, gap, ← inf_assoc, inf_idem]
  rw [gap, gap, inf_eq_right.mpr (hj.mono inf_le_left)] at e
  exact (sub_right_inj.mp e).ge

def win (o : Y) (w : PosReal) (u : BTWin o w) : BTWin (j o) w :=
  ⟨⟨j u.val.val, hj.mono u.val.lower, (hj.mono u.val.upper).trans_eq (hj.shifts ..)⟩⟩

/-- Restricted clip in a dimmer, returned to the containing window. -/
def dplug {o : Y} {p : Z} (d : BT.Dimmer o p) (w : PosReal) (x : Y) : BTWin (j o) w :=
  hj.win o w (d.emb w (BTWin.clip p w (d.restrict x)))

end LeftEmb
