module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Stitch

/-!
# Three-frame estimate by two words

A variation on G9c. In the same spirit of changing coordinates in
an independent product and cancelling nearly opposite tags, we get
by with two words x,y. Put k=y−x. We compare

  U : low centers s(x)+u(y)
  V : high centers u(k)+t(y)

(V uses the (k,y) coordinates). Their distance is controlled in
quadrature because of crossed pairings: besides the single shear we
use a quadrilateral comparison (`skew`). We apply the common contraction
adding L(k), then 2F(x), to expose s(x) and t(x) respectively.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Loom
open Logic.Langlands.Pulse

/-- Two-word ports (subscripts denote the complementary word kept fixed). -/
structure Two (A B : Alphabet) where
  x : Port A B
  y : Port A B
  k : Port A B  -- k_y
  n : Port A B  -- y_k
  z : Port A B  -- x_k

variable [Scope] [Clock] {R : ∀ [Tick], Rack} {A B : ∀ [Tick], Alphabet}
  {a : ∀ [Tick], Axis R A} {r e : HR}

/-- Geometry of the coarse and full lines in two words. -/
structure Shifts (a : ∀ [Tick], Axis R A) (p : ∀ [Tick], Two A B) : Prop where
  xy : Plaid R p.x p.y
  kn : Plaid R p.k p.n
  full : Hazy (R.run p.z a.F) (R.run p.x a.F)
  cold : Hazy (R.run p.x a.m) (R.run p.k a.m)
  cold' : Hazy (R.run p.z a.m) (R.run p.n a.m)
  joint : Hazy (R.run p.x a.m + R.run p.y a.m) (R.run p.k a.m + R.run p.n a.m)
  coarse : Hazy (R.run p.k a.L + R.run p.x a.F) (R.run p.y a.L + R.run p.x a.F)

/-- Hot flags stable under complement changes and nonnegative against
hot coarse. Low-hot pairing lower bounds after shears. -/
structure Slant (r e : HR) (p : ∀ [Tick], Two A B) (s : ∀ [Tick], Knot a) : Prop
    extends Stitch r e s where
  same : Hazy (R.run p.n s.Q) (R.run p.y s.Q)
  same' : Hazy (R.run p.z s.Q) (R.run p.x s.Q)
  posX : 0 ≤ dot (R.run p.x s.Q) (R.run p.k a.L)
  posY : 0 ≤ dot (R.run p.y s.Q) (R.run p.k a.L)
  crossX : -e^2 ≤ dot (R.run p.x s.C) (R.run p.k s.Q)
  crossY : -e^2 ≤ dot (R.run p.y s.C) (R.run p.k s.Q)
  crossZ : -e^2 ≤ dot (R.run p.z s.C) (R.run p.n s.Q)

private lemma stack {p q : ∀ [Tick], Port A B} (h : Plaid R p q)
    (s t : ∀ [Tick], Knot a) :
    Hazy (R.run p s.D + R.run q t.D)
      ((R.run p s.Q + R.run q t.Q) + (R.run p a.m + R.run q a.m)) :=
  h.exchange ..

variable {p : ∀ [Tick], Two A B} (h : Shifts a p)
  {s u t : ∀ [Tick], Knot a}
  (i : Slant r e p s) (j : Slant r e p u) (k : Slant r e p t)

include h i j k in
private lemma uv_gap {w : HR} (hw : 0 ≤ w)
    (hw' : (gap s.D u.D)^2 + (gap u.D t.D)^2 ≤ w^2) :
    gap (R.run p.x s.C + R.run p.y u.C) (R.run p.k u.D + R.run p.n t.D)
      ≤ w + 4*e := by
  have : 0 ≤ e := i.err
  let U : ∀ [Tick], R.Flag B := R.run p.x s.C + R.run p.y u.C
  let V : ∀ [Tick], R.Flag B := R.run p.k u.D + R.run p.n t.D
  have tu : Tame U := (i.c.tame.run _).plus (j.c.tame.run _)
  have tv : Tame V := (j.d.tame.run _).plus (k.d.tame.run _)
  have x : -(gap s.D u.D + 2*e)^2 / 2 - e^2 ≤ dot U (R.run p.k u.Q) := by
    refine le_trans ?_ (dot_super ..)
    linarith only [i.skew j.toStitch h.cold i.crossX,j.crossY]
  have y : -(gap u.D t.D + 2*e)^2 / 2 ≤ dot U (R.run p.y t.Q) := by
    refine le_trans ?_ (dot_super ..)
    rw [h.xy.clear i.c k.q,zero_add]
    have g : -e^2 ≤ dot (R.run p.y u.C) (R.run p.y u.Q) := by rw [dot_run]; exact j.cross
    linarith only [j.skew k.toStitch (.refl _) g]
  have g : (-(gap s.D u.D + 2*e)^2 / 2 - e^2) + (-(gap u.D t.D + 2*e)^2 / 2) +
      (r+r) ≤ dot (R.run p.k u.D + R.run p.n t.D) U := by
    rw [(stack h.kn u t).gsubst_dot tu]
    refine le_trans (add_le_add (le_trans (add_le_add ?_ ?_) (dot_super ..)) ?_) (dot_super ..)
    · rw [dot_comm]; exact x
    · rw [k.same.gsubst_dot tu,dot_comm]; exact y
    · rw [← h.joint.gsubst_dot tu,dot_comm]
      unfold U; rw [h.xy.mix i.c j.c i.m i.m,i.stroke,j.stroke]
  apply le_of_sq_le_sq _ (by positivity)
  change gap U V ^ 2 ≤ _
  rw [tu.gsq tv]
  unfold U V
  rw [gap2_eq,h.xy.mix i.c j.c i.c j.c,h.kn.mix j.d k.d j.d k.d,dot_comm (_+_)]
  have b : gap s.D u.D ≤ w := le_of_sq_le_sq (by linarith only [hw',sq_nonneg (gap u.D t.D)]) hw
  have c : gap u.D t.D ≤ w := le_of_sq_le_sq (by linarith only [hw',sq_nonneg (gap s.D u.D)]) hw
  unfold U at g
  linarith only [g,i.cn,j.cn,(abs_le.mp j.dn).2,(abs_le.mp k.dn).2,sq_nonneg e,
    mul_le_mul_of_nonneg_right b this,mul_le_mul_of_nonneg_right c this,hw']

include h i j in
private lemma loss :
    gap2 (R.run p.x s.D + R.run p.y u.D) (R.run p.k a.L) ≤
    gap2 (R.run p.x s.D + R.run p.y u.D) (R.run p.y a.L) + (2*e)^2 := by
  have g : -r ≤ dot (R.run p.x s.D + R.run p.y u.D) (R.run p.k a.L) := by
    rw [(stack h.xy s u).gsubst_dot (i.l.tame.run p.k)]
    refine le_trans ?_ (dot_super ..)
    rw [h.joint.gsubst_dot (i.l.tame.run p.k),h.kn.left i.m i.m i.l,i.boundary]
    exact le_add_of_nonneg_left ((add_nonneg i.posX j.posY).trans (dot_super ..))
  have tiny := pow_le_pow_left₀ (gap_nonneg ..) j.opp 2
  rw [(j.d.tame.plus j.l.tame).power,dot_plus,j.coarse] at tiny
  rw [gap2_eq,gap2_eq,dot_run,dot_run,h.xy.right i.d j.d i.l]
  linarith only [g,tiny,(abs_le.mp j.dn).1,sq_nonneg e]

include h i in
private lemma alongY {z : ∀ [Tick], R.Flag A} (tz : Blank z) :
    Along (R.run p.x a.F) (R.run p.x a.m) (R.run p.y z) :=
  (i.slide.run p.x).opp.along (tz.tame.run _) (by
    rw [h.xy.symm.clear tz i.f,h.xy.symm.clear tz i.m,add_zero])

section
variable {X : ∀ [Tick], Type*} [∀ [Tick], MetricSpace X] [∀ [Tick], Zero X]
  [∀ [Tick], Add X] [∀ [Tick], CAT0Cone X] [∀ [Tick], SectorPlus X]

private lemma tr2 (x y z : ∀ [Tick], X) :
    gap (x+z+z) (y+z+z) ≤ gap x y :=
  (gap_tr ..).trans (gap_tr ..)

end

include h i j in
private lemma left_end :
    gap (((R.run p.x s.D + R.run p.y u.D) + R.run p.k a.L) + R.run p.x a.F + R.run p.x a.F)
      (R.run p.x s.D + R.run p.x a.F + R.run p.x a.F) ≤ 2*e + e := by
  have m := ((i.slide.run p.x).plus (alongY h i j.d)).dist (alongY h i i.l)
  have l := seam_swap _ _ _ ((i.d.tame.run p.x).plus (j.d.tame.run p.y)) (i.l.tame.run p.k)
    (i.l.tame.run p.y) (i.f.tame.run p.x) h.coarse m (loss h i j)
    (by have := i.err; positivity)
  refine (gap_triangle ..).trans (add_le_add l ?_)
  exact (tr2 ..).trans ((h.xy.dropR ..).trans j.opp)

include h j k in
private lemma right_end :
    gap (((R.run p.k u.D + R.run p.n t.D) + R.run p.k a.L) + R.run p.x a.F + R.run p.x a.F)
      (R.run p.x t.D + R.run p.x a.F + R.run p.x a.F) ≤ e + (2*e + e) := by
  have rot : gap (R.run p.n t.D) (R.run p.z t.D) ≤ 2*e+e := by
    refine (gap_triangle _ (R.run p.z t.C) _).trans (add_le_add ?_ ?_)
    · rw [gap_comm]; exact k.shear h.cold' k.crossZ
    · rw [gap_run]; exact k.link
  have hazy : Hazy (R.run p.z t.D + R.run p.x a.F) (R.run p.x t.D + R.run p.x a.F) :=
    ((Hazy.refl _).plus h.full.symm).trans
      ((k.undo p.z).trans (k.same'.trans (k.undo p.x).symm))
  rw [← Hazy.gsubst₂ (.refl _) (hazy.plus (.refl _))]
  refine (tr2 ..).trans ((gap_triangle ..).trans (add_le_add ?_ rot))
  exact (h.kn.dropL ..).trans j.opp

include h i j k in
/-- Squared triangle estimate. -/
theorem triangle {w : HR} (hw : 0 ≤ w)
    (hw' : (gap s.D u.D)^2 + (gap u.D t.D)^2 ≤ w^2) :
    gap s.D t.D ≤ w + 13*e := by
  have mid : gap (R.run p.x s.D + R.run p.y u.D)
      (R.run p.k u.D + R.run p.n t.D) ≤ e+e + (w+4*e) := by
    refine (gap_triangle ..).trans (add_le_add ?_ (uv_gap h i j k hw hw'))
    rw [gap_comm]
    refine (gap_plus ..).trans ?_
    rw [gap_run,gap_run]
    exact add_le_add i.link j.link
  have l := left_end h i j
  rw [gap_comm] at l
  have hs := i.slide.run p.x
  have ht := k.slide.run p.x
  rw [← gap_run p.x, ← hs.dist ht,
    ← (hs.plus hs.opp.along_self).dist (ht.plus ht.opp.along_self)]
  rw [show w + 13*e = (2*e+e)+(e+e+(w+4*e))+(e+(2*e+e)) by ring]
  refine (gap_triangle4 ..).trans (add_le_add (add_le_add l ?_) (right_end h j k))
  exact (tr2 ..).trans ((gap_tr ..).trans mid)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Loom
