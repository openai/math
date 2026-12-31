module

public import OAI.NumberTheory.Langlands.LMS.Stage.Anchor.AnchorLine
public import OAI.NumberTheory.Langlands.LMS.Stage.ExtensionJump
import OAI.NumberTheory.Langlands.LMS.Stage.Anchor.AnchorOps
import OAI.NumberTheory.Langlands.LMS.Centered

/-!
# Carrying anchors

Any jump carries an anchor (register scheme and its lines).
This uses only the action on centered points. Being parallel, and
longitude, thus pass to the image.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Stage

open EN Lab

variable {V : Type} {n : V → ℝ}
  {C : Ac.{0}} [Tensor C] [Rows C] {S : Stage C n} {K : LabelKit}
  {A B : Lab K}
  {D : Ac.{0}} [Tensor D] [Rows D] {T : Stage D n}

namespace Anchor

variable (a : S.Anchor K) (j : Jump S T)

@[instance_reducible]
def jump : T.Anchor K where
  reg := a.reg.seq j.reg
  D A t := j.map .gen (a.D A t)
  zero A := by rw [a.zero, j.map_zero]
  centered A t := j.centered .gen (a.centered A t)
  d A t := by
    apply le_antisymm (T.neutral.nonpos _)
    rw [← a.d A t]
    exact j.d_le (a.centered A t)
  line p A s t := by
    rw [← j.map_sun p (a.centered A s), ← j.map_sun p (a.centered A t),
      j.norm .gen (a.centered A 1)]
    exact (j.dist_map p (a.centered_orbit p A s) (a.centered_orbit p A t)).trans
      (a.line p A s t)
  act {A B} e t := by
    rw [← a.act e, j.map_act .gen _ (a.centered A t)]
    rfl
  mul A B t := by
    rw [a.mul A B]
    exact j.map_regMul .gen a.reg (a.centered A t) (a.centered B t)
  control {A B} e he t ht := by
    let x := S.G.regMul a.reg (a.D A t) (0 : S.G (a.reg.row B))
    have hc := a.centered A t
    have hz := S.G.centered_zero (a.reg.row B)
    have hx : S.G.Centered x := (hc.mul hz).act _

    have h : T.G.act (j.reg.iso (a.reg.iso e)) (j.map .gen x) = j.map .gen x := by
      rw [← j.map_act .gen _ hx]
      exact congrArg _ (a.control e he t ht)
    unfold x at h
    rw [j.map_regMul .gen a.reg hc hz, j.map_zero] at h
    exact h

theorem rate_jump (A) : (a.jump j).rate A = a.rate A :=
  congrArg (· ^ 2) (j.norm .gen (a.centered A 1))

theorem orbit_jump (p A t) :
    (a.jump j).orbit p A t = j.map p (a.orbit p A t) :=
  (j.map_sun p (a.centered A t)).symm

theorem lon_jump (p) {x : S.sys p (a.reg.row A)} (hx : (S.sys p).Centered x) :
    (a.jump j).lon p (j.map p x) = a.lon p x :=
  j.J_map p (a.centered A 1) hx

theorem parallel_jump (p) {x : S.sys p (a.reg.row A)} (hx : (S.sys p).Centered x) :
    (a.jump j).Parallel p (j.map p x) ↔ a.Parallel p x := by
  rw [show (a.jump j).Parallel p (j.map p x) =
    (T.J p (j.map .gen (a.D A 1)) (j.map p x) +
      T.J p (j.map .gen (a.D A (-1))) (j.map p x) = 0) from rfl,
    j.J_map p (a.centered A 1) hx, j.J_map p (a.centered A (-1)) hx, Parallel]

end Anchor
end OAI.NumberTheory.Langlands.LMS.Stage
