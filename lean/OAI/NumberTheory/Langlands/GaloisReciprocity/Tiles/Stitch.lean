module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Plaid
import OAI.NumberTheory.Langlands.CAT0Sector
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ClockOps

/-!
# Single word crossing estimates
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
open Logic.Langlands.Pulse

section
variable {X : Type*} [MetricSpace X] [Zero X] [Add X] [CAT0Cone X] [SectorPlus X]

private lemma twice (x : X) : x+x = dilate 2 x := by
  simp [SectorPlus.plus,coneAdd]

private lemma offset (x y : X) : x+x+y+y = (x+y)+(x+y) := by
  rw [twice,twice, SectorPlus.plus x y, dilate_coneAdd _ _ (by norm_num)]
  simpa [SectorPlus.plus,one_add_one_eq_two] using
    coneAdd_flow (dilate 2 x) y zero_le_one zero_le_one

end

variable [Scope] [Clock]
section
variable {X : ∀ [Tick], Type*} [∀ [Tick], MetricSpace X] [∀ [Tick], Zero X]
  [∀ [Tick], Add X] [∀ [Tick], CAT0Cone X] [∀ [Tick], SectorPlus X]
  (x y z : ∀ [Tick], X)

private lemma dot_twice : dot x (y+y) = 2 * dot x y := by
  rw [dot_comm,dot_comm x, two_mul,dot,dot,← ink_add]
  apply ink_congr; pulse
  rw [twice,pairing_dilate _ _ (by norm_num),two_mul]

private lemma midpoint_sq (p : ∀ [Tick], X) :
    gap2 p (x+y) + gap2 x y ≤ (gap2 p (x+x) + gap2 p (y+y)) / 2 := by
  rw [gap2_eq,dot_plus,gap2_eq,gap2_eq,dot_plus,dot_twice,gap2_eq,dot_plus,dot_twice]
  linarith only [dot_super x y p,dot_comm x p,dot_comm y p,dot_comm p (x+y)]

lemma midpoint_translate :
    gap2 (x+y+z+z) ((x+z)+(y+z)) ≤ gap2 x y - gap2 (x+z) (y+z) := by
  rw [le_sub_iff_add_le]
  refine (midpoint_sq ..).trans ?_
  have trans (u : ∀ [Tick], X) :
      gap2 (x+y+z+z) ((u+z)+(u+z)) ≤ gap2 (x+y) (u+u) := by
    simp only [← offset]
    exact (gap2_tr ..).trans (gap2_tr ..)
  have g' : gap2 (x+y) (x+x) ≤ gap2 y x := by
    simpa only [plus_comm] using gap2_tr y x x
  linarith only [trans x,trans y,g',gap2_comm x y,gap2_tr x y y]

lemma seam_swap {w : ∀ [Tick], X} {r : HR}
    (tx : Tame x) (ty : Tame y) (tw : Tame w) (tz : Tame z)
    (e : Hazy (y+z) (w+z)) (keep : gap (x+z) (w+z) = gap x w)
    (loss : gap2 x y ≤ gap2 x w + r^2) (hr : 0 ≤ r) :
    gap (x+y+z+z) (x+w+z+z) ≤ r := by
  have q := midpoint_translate x w z
  rw [← (tx.plus tz).gsq (tw.plus tz),keep,tx.gsq tw,sub_self] at q
  have b : Hazy (x+w+z+z) ((x+z)+(y+z)) :=
    (hazy_gap2.mpr (q.antisymm (gap2_nonneg ..))).trans ((Hazy.refl _).plus e.symm)
  rw [Hazy.gsubst₂ (.refl _) b]
  apply le_of_sq_le_sq _ hr
  rw [(((tx.plus ty).plus tz).plus tz).gsq ((tx.plus tz).plus (ty.plus tz))]
  refine (midpoint_translate ..).trans ?_
  rw [← (tx.plus tz).gsq (ty.plus tz),Hazy.gsubst₂ (.refl _) e,keep,tx.gsq tw]
  linarith only [loss]

end

namespace Loom

/-- Common full and coarse lines in one word. -/
structure Axis (R : Rack) (A : Alphabet) where
  F : R.Flag A
  m : R.Flag A
  L : R.Flag A

/-- A pair of frames, represented by low center and high uncentered response. -/
structure Knot {R : Rack} {A : Alphabet} (a : Axis R A) where
  C : R.Flag A
  Q : R.Flag A

/-- High center. -/
def Knot.D {R : Rack} {A : Alphabet} {a : Axis R A} (i : Knot a) := i.Q + a.m

variable {R : ∀ [Tick], Rack} {A B : ∀ [Tick], Alphabet}
  {a : ∀ [Tick], Axis R A}

/-- Local frame law. `r` the squared coarse radius. `e` a common error. -/
structure Stitch (r e : HR) (i : ∀ [Tick], Knot a) : Prop where
  err : 0 ≤ e
  c : Blank i.C
  q : Blank i.Q
  m : Blank a.m
  l : Blank a.L
  f : Blank a.F
  coarse : dot a.L a.L = r
  boundary : dot a.m a.L = -r
  stroke : dot i.C a.m = r
  along : Along a.m a.F i.Q
  cn : dot i.C i.C ≤ r + e^2
  dn : |dot i.D i.D - r| ≤ e^2
  link : gap i.C i.D ≤ e
  opp : gap (i.D+a.L) 0 ≤ e
  cross : -e^2 ≤ dot i.C i.Q

namespace Stitch

variable {r e : HR} {i j : ∀ [Tick], Knot a} (h : Stitch r e i)
  {p q : ∀ [Tick], Port A B}
include h

lemma d : Blank i.D := h.q.plus h.m

lemma slide : Along a.F a.m i.D :=
  (h.along.plus h.along.opp.along_self).symm

lemma undo (s : ∀ [Tick], Port A B) :
    Hazy (R.run s i.D + R.run s a.F) (R.run s i.Q) := by
  simpa only [Knot.D,Rack.run_add] using h.along.cancel.run s

/-- From one cold-hot crossing to a shear. -/
lemma shear (m : Hazy (R.run p a.m) (R.run q a.m))
    (g : -e^2 ≤ dot (R.run p i.C) (R.run q i.Q)) :
    gap (R.run p i.C) (R.run q i.D) ≤ 2*e := by
  have lo : r-e^2 ≤ dot (R.run p i.C) (R.run q i.D) := by
    simp only [Knot.D,Rack.run_add]
    rw [dot_comm]
    refine le_trans ?_ (dot_super ..)
    rw [← m.gsubst_dot (h.c.tame.run p),dot_run,dot_comm a.m,h.stroke,dot_comm]
    linarith
  apply le_of_sq_le_sq _ (by have := h.err; positivity)
  rw [(h.c.tame.run p).gsq (h.d.tame.run q),gap2_eq,dot_run,dot_run]
  linarith [h.cn,(abs_le.mp h.dn).2]

/-- Replacing the high factor by another one. This quadrilateral
step permits using two instead of three words. -/
lemma skew (h' : Stitch r e j)
    (m : Hazy (R.run p a.m) (R.run q a.m))
    (g : -e^2 ≤ dot (R.run p i.C) (R.run q i.Q)) :
    -2 * dot (R.run p i.C) (R.run q j.Q) ≤ (gap i.D j.D + 2*e)^2 := by
  have d := (abs_le.mp (dot_quad _ _ _ _ ((h.c.tame.run p).mgap (h.d.tame.run q))
    ((h'.q.tame.run q).mgap (h.q.tame.run q)))).1
  have dq : gap j.Q i.Q = gap i.D j.D :=
    (gap_comm ..).trans (h.along.dist h'.along).symm
  rw [dot_run,dot_run,gap_run,dq] at d
  have t₁ : dot j.D i.D = _ := h'.along.translate h.slide.symm
  have t₂ : dot i.D i.D = _ := h.along.translate h.slide.symm
  rw [dot_comm j.Q,dot_comm j.D] at t₁
  rw [dot_comm i.Q] at t₂
  linarith only [d,t₁,t₂,g,h.d.tame.gsq h'.d.tame,gap2_eq i.D j.D,
    (abs_le.mp h.dn).2,(abs_le.mp h'.dn).1,
    mul_le_mul_of_nonneg_right (h.shear m g) (gap_nonneg i.D j.D)]

end Stitch

end Loom
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
