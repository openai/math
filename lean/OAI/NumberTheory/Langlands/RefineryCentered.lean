module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.TensorOps
public import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Ray

/-!
# Centering on the reference space
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega

open Arith

section

variable {R : Arith} [LMS.CompletionTheory.{0}] {A B C : Row R.B} (v : R.Place)

theorem _root_.OAI.NumberTheory.Langlands.Port.cross_sys_left (p : Port A.obj B.obj) (x : v.system A) (y : v.system C) :
    v.system.cross (p.sys (B := B) v x) y = v.system.cross x y := by
  obtain ⟨_,e,rfl⟩ := p.exists_row
  rw [Port.sys_mk, LMS.cross_act_left, LMS.cross_mul_left]
  simp

theorem _root_.OAI.NumberTheory.Langlands.Port.cross_sys_right (p : Port A.obj B.obj) (x : v.system C) (y : v.system A) :
    v.system.cross x (p.sys (B := B) v y) = v.system.cross x y := by
  rw [LMS.cross_comm, Port.cross_sys_left, LMS.cross_comm]

theorem _root_.OAI.NumberTheory.Langlands.Port.centered_sys (p : Port A.obj B.obj) (x : v.system A) :
    v.system.Centered (p.sys (B := B) v x) ↔ v.system.Centered x := by
  simp only [LMS.centered_iff, Port.cross_sys_left, Port.cross_sys_right]

end

variable {R : Arith} {W : Wires R} (M : Mega W) [M.Quality]
variable [LMS.CompletionTheory.{0}] {v : M.S.Place} (s : Specialization v)
variable {M s} {z w : Set Wire}

namespace Ref

def cross (x y : M.Ref s) : ℝ := v.system.cross x.pt y.pt

def Centered (x : M.Ref s) : Prop := v.system.Centered x.pt

theorem centered_iff (x : M.Ref s) : x.Centered ↔ x.cross x = 0 :=
  v.system.centered_iff x.pt

theorem isClosed_centered : IsClosed {x : M.Ref s | x.Centered} :=
  (v.system.isClosed_centered _).preimage Cell.isometry_pt.continuous

theorem geoConvex_centered : GeoConvex {x : M.Ref s | x.Centered} := by
  intro x hx y hy t ht ht'
  change v.system.Centered _
  rw [Cell.pt_interp]
  exact v.system.geoConvex_centered _ hx hy ht ht'

@[simp] theorem centered_zero : (0 : M.Ref s).Centered :=
  v.system.centered_zero _

theorem centered_placed {a : Word} (e : a.Placement) (x : v.system (M.wordRow a)) :
    (M.placed s e x).Centered ↔ v.system.Centered x :=
  Port.centered_sys (A := M.wordRow a) (B := M.hubRow) v (M.land e) x

variable [s.Good]

theorem Centered.smul {x : M.Ref s} (hx : x.Centered) (g : Sym) :
    (g • x).Centered := by
  obtain ⟨_,h⟩ := M.quality.lifts g
  rw [Centered, ← h.turn, turn_act]
  exact LMS.Centered.act hx _

variable (M s) in
theorem centered_sun (p t) :
    (shift (M.sun s p t) (-rk (M.sun s p t))).Centered := by
  rw [← Cell.rk_pt, Centered, Cell.pt_shift, pt_sun, sunPt_app, s.rk_app, ← s.app_shift]
  exact (s.solar.centered_iff _).mpr (LMS.centered_shift ..)

theorem cross_tensor_left {x y : M.Ref s} (d : Apart x y) (u : M.Ref s) :
    (x.tensor y).cross u = x.cross u + y.cross u := by
  obtain ⟨z,⟨j⟩,hz,hz',hx,hy⟩ := split_apart d
  obtain ⟨l,hl⟩ := j.exists_sendL hz hx
  obtain ⟨r,hr⟩ := j.exists_sendR hz' hy
  simp only [cross, j.pt_tensor hz hz' hx hy hl hr, ← hl, ← hr, Split.combine,
    Split.sendL, Split.sendR, LMS.cross_act_left, LMS.cross_mul_left, Port.cross_sys_left]

theorem Centered.tensor {x y : M.Ref s} (hx : x.Centered) (hy : y.Centered) :
    (x.tensor y).Centered := by
  by_cases d : Apart x y
  · rw [centered_iff, cross_tensor_left d]
    rw [cross,cross,LMS.Centered.cross_left hx,LMS.Centered.cross_left hy,add_zero]
  · rw [tensor_eq_zero d]
    exact centered_zero

theorem dist_tensor_sq {x x' y y' : M.Ref s} (d : Apart (x,x') (y,y')) :
    dist (x.tensor y) (x'.tensor y') ^ 2 = dist x x'^2 + dist y y'^2 +
      2 * (x.cross y + x'.cross y' - x.cross y' - x'.cross y) := by
  obtain ⟨z,⟨j⟩,hz,hz',hx,hy⟩ := lives_apart M d
  obtain ⟨a,b⟩ := lives_prod hx
  obtain ⟨c,k⟩ := lives_prod hy
  obtain ⟨l,hl⟩ := j.exists_sendL hz a
  obtain ⟨l',hl'⟩ := j.exists_sendL hz b
  obtain ⟨r,hr⟩ := j.exists_sendR hz' c
  obtain ⟨r',hr'⟩ := j.exists_sendR hz' k
  rw [← Cell.dist_pt, ← Cell.dist_pt x, ← Cell.dist_pt y,
      j.pt_tensor hz hz' a c hl hr, j.pt_tensor hz hz' b k hl' hr']
  simp only [cross, ← hl, ← hr, ← hl', ← hr', Split.combine, Split.sendL, Split.sendR,
    LMS.dist_act, LMS.dist_mul_sq, Port.dist_sys, Port.cross_sys_left, Port.cross_sys_right]

theorem centered_dist_tensor_sq {x x' y y' : M.Ref s}
    (hx : x.Centered) (hx' : x'.Centered) (d : Apart (x,x') (y,y')) :
    dist (x.tensor y) (x'.tensor y') ^ 2 = dist x x'^2 + dist y y'^2 := by
  simp [dist_tensor_sq d, cross, LMS.Centered.cross_left hx, LMS.Centered.cross_left hx']

end Ref

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega
