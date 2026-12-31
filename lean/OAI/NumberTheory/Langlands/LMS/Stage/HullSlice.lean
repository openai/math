module

public import OAI.NumberTheory.Langlands.LMS.Stage.Hull
public import OAI.NumberTheory.Langlands.LMS.Stage.Slice.Reflect
public import OAI.NumberTheory.Langlands.LMS.Stage.Anchor.AnchorJump
import OAI.NumberTheory.Langlands.LMS.Stage.Anchor.AnchorOps
import OAI.NumberTheory.Langlands.LMS.Centered

/-!
# The hull gives a reflecting slice

Key point on reindexing: the anchor register on a label is already
a seed row. In a candidate with hull, the registers for the transported
anchor are thus hull registers. When computing with products
we must intertwine with the coherence isomorphisms; testing the pullback
bound on an extension involves triple composition.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Stage

open EN Lab

variable {V : Type} {n : V → ℝ}
  {C : Ac.{0}} [Tensor C] [Rows C] {S : Stage C n} {K : LabelKit}
  {A B : Lab K}
  {D : Ac.{0}} [Tensor D] [Rows D] {T : Stage D n}

/-- Composition unwinding. -/
private theorem seq_mul {G : SG} (f : SGFun G (Row.core C)) (g : SGFun (Row.core C) (Row.core D))
    (L : LMS D) {U V : G} (y : L (g.row (f.row U))) (z : L (g.row (f.row V))) :
    L.regMul (f.seq g) y z =
      L.act (g.iso (f.mulIso U V)) (L.regMul g y z) := by
  rw [regMul, regMul, ← L.act_trans]
  rfl

private theorem seq_seq_mul {E : Ac.{0}} [Tensor E] [Rows E] {G : SG}
    (f : SGFun G (Row.core C)) (g : SGFun (Row.core C) (Row.core D))
    (h : SGFun (Row.core D) (Row.core E)) (L : LMS E)
    {U V : G} (y : L (h.row (g.row (f.row U)))) (z : L (h.row (g.row (f.row V)))) :
    L.regMul ((f.seq g).seq h) y z =
      L.act (h.iso (g.iso (f.mulIso U V))) (L.regMul (g.seq h) y z) := by
  rw [seq_mul, seq_mul, ← L.act_trans]
  have he : h.iso ((f.seq g).mulIso U V) =
      (h.iso (g.mulIso (f.row U) (f.row V))).trans (h.iso (g.iso (f.mulIso U V))) :=
    h.iso_seq _ _
  rw [he]

namespace Hull

variable {k : Candidate S} (H : Hull k) (a : S.Anchor K)

@[instance_reducible]
def slice : Slice (a.jump k.j) where
  keep p {A} x := H.Named p (A := a.reg.row A) x
  closed p A := H.closed p (a.reg.row A)
  convex p A := H.geoConvex p (a.reg.row A)
  centered hx := hx.centered
  orbit p A t := by
    rw [a.orbit_jump]
    exact H.named_seed p (a.centered_orbit ..)
  act e _ hx := hx.act (a.reg.iso e)
  prod {p A B x y} hx hy := by
    have h := seq_mul a.reg k.reg (k.sys p) (U := A) (V := B) x y
    change H.Named p ((k.sys p).regMul (a.reg.seq k.reg) (A := A) (B := B) x y)
    rw [h]
    exact (hx.mul hy).act _
  dilate t hx := hx.dilate t
  sun p _ _ hx := hx.sun p

theorem slice_jump (p) {x : S.sys p (a.reg.row A)} (hx : (S.sys p).Centered x) :
    (H.slice a).keep p (k.j.map p x) :=
  H.named_seed p hx

theorem slice_reflects : (H.slice a).Reflects := by
  intro D _ _ T j hj
  constructor
  case prox =>
    intro A r z hz x hx
    exact H.pull_obj j hj r z hz hx
  case split =>
    intro p A B x hx y z hy hz
    let e := a.reg.mulIso A B
    have hi : k.reg.iso e.symm = (k.reg.iso e).symm := k.reg.iso_inv _
    have ha : H.Named p (A := a.reg.row (A.prod B)) x := hx
    let x' := (k.sys p).act (k.reg.iso e).symm x
    have ha' : H.Named p (A := a.reg.row A * a.reg.row B) x' := by
      unfold x'
      rw [← hi]
      exact ha.act e.symm
    have he : (k.sys p).act (k.reg.iso e) x' = x := (k.sys p).act_act_symm ..
    obtain ⟨u, v, hu, hv, h⟩ := H.pull_split j hj ha' hy hz
    refine ⟨u, v, hu, hv, ?_⟩
    change dist x ((k.sys p).regMul (a.reg.seq k.reg) (A := A) (B := B) u v) =
      dist (j.map p x) ((T.sys p).regMul ((a.reg.seq k.reg).seq j.reg) (A := A) (B := B) y z)
    rw [seq_seq_mul, seq_mul a.reg k.reg, ← he,
      j.map_act p _ ha'.centered, (k.sys p).dist_act, (T.sys p).dist_act]
    exact h

end Hull
end OAI.NumberTheory.Langlands.LMS.Stage
