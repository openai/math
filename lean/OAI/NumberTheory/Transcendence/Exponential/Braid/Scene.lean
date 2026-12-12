module

public import OAI.NumberTheory.Transcendence.Tensor.Price

/-!
# Geometry for exponential braids

A near-flat planar configuration with a state chord `o-t`, and rail
`w-a-b-t`. The reset point `r` between `o` and `b` lets us save first
order in the triangle price (in `d`, times squared slope `h²`) while
paying second order for the associated detour. See P4 §§13–14.

We package just the needed distance inequalities to later avoid
coordinates throughout the pricing argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Braid

open Tensor

structure Scene where
  -- External
  o : Plane
  t : Plane
  w : Plane
  a : Plane
  b : Plane
  -- Reset
  r : Plane
  -- Chord sites (spine gates; rough low-rank route)
  u : Plane
  v : Plane
  p : Plane

namespace Scene

variable (g : Scene)

/-- Shared-label price per bit for the triangle through `a`. -/
def wa := perim3 g.o g.a g.t

/-- Through `b`. -/
def wb := perim3 g.o g.b g.t

/-- Through reset. -/
def wr := perim3 g.o g.r g.t

/-- The first-order gap and small-detour estimates in the scene. -/
structure Good (h d : ℝ) : Prop where
  dist_ot_le : dist g.o g.t ≤ 5
  dist_wt : dist g.w g.t = 5
  dist_wa : dist g.w g.a = 3
  dist_wb : dist g.w g.b = 4
  dist_ab : dist g.a g.b = 1
  dist_bt : dist g.b g.t = 1
  dist_at : dist g.a g.t = 2
  spine : dist g.o g.u + dist g.u g.v + dist g.v g.t = dist g.o g.t
  port_a : dist g.a g.u ≤ 10 * h
  port_b : dist g.b g.v ≤ 10 * h
  work : dist g.o g.a + dist g.a g.r + dist g.r g.b + dist g.b g.t
    ≤ dist g.o g.t + 100 * h^2
  split : dist g.o g.r + dist g.r g.b = dist g.o g.b
  gap : g.wr + d * h^2 ≤ g.wb
  detour : dist g.a g.r + dist g.r g.t ≤ 2 + 50 * d^2 * h^2
  op : 1 ≤ dist g.o g.p
  rough : dist g.o g.p + dist g.p g.t = dist g.o g.t
  rough_fee : dist g.w g.o + dist g.o g.p + dist g.p g.a ≤ 3 + 300 * h^2

theorem chord_le_wa : dist g.o g.t ≤ g.wa := by
  unfold wa perim3
  rw [dist_comm g.t]
  linarith only [dist_triangle g.o g.a g.t]

theorem chord_le_wb : dist g.o g.t ≤ g.wb := by
  unfold wb perim3
  rw [dist_comm g.t]
  linarith only [dist_triangle g.o g.b g.t]

theorem chord_le_wr : dist g.o g.t ≤ g.wr := by
  unfold wr perim3
  rw [dist_comm g.t]
  linarith only [dist_triangle g.o g.r g.t]

variable {g} {h d : ℝ}

theorem Good.wb_le_wa (H : g.Good h d) : g.wb ≤ g.wa := by
  unfold wa wb perim3
  linarith only [H.dist_ab, H.dist_at, H.dist_bt, dist_triangle g.o g.a g.b]

theorem Good.wa_le (H : g.Good h d) : g.wa ≤ dist g.o g.t + 50 * h^2 := by
  unfold wa perim3
  rw [dist_comm g.t]
  linarith only [dist_triangle g.a g.r g.b, H.dist_ab, H.dist_bt, H.dist_at, H.work]

theorem Good.rough_fee_b (H : g.Good h d) :
    dist g.w g.o + dist g.o g.p + dist g.p g.b ≤ 4 + 300 * h^2 := by
  linarith only [H.rough_fee, H.dist_ab, dist_triangle g.p g.a g.b]

private def pt (x y : ℝ) : Plane := !₂[x,y]

private def secant (t : ℝ) : ℝ := √(1 + t^2)

private theorem secant_bounds (t : ℝ) :
    1 ≤ secant t ∧ secant t ≤ 1 + t^2 / 2 := by
  unfold secant
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩⟩
  · linarith only [sq_nonneg t]
  · linarith only [sq_nonneg (t^2)]

private theorem dist_pt {x y u v : ℝ} :
    dist (pt x y) (pt u v) = √((x - u)^2 + (y - v)^2) := by
  simp [pt, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq]

private theorem flat {x y z : ℝ} (hz : 0 ≤ z) (hx : y - x = z) :
    dist (pt x 0) (pt y 0) = z := by
  rw [dist_comm, dist_pt, hx, sub_self, zero_pow (by decide), add_zero, Real.sqrt_sq hz]

private theorem slope_dist {x y u v L t : ℝ} (hL : 0 ≤ L)
    (he : (x - u)^2 + (y - v)^2 = L^2 * (1 + t^2)) :
    dist (pt x y) (pt u v) = L * secant t := by
  rw [dist_pt, he, Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL]
  rfl

private theorem cap_dist {x y u v L e : ℝ} (hL : 1/2 ≤ L) (he : 0 ≤ e)
    (heq : (x - u)^2 + (y - v)^2 = L^2 + e) :
    dist (pt x y) (pt u v) ≤ L + e := by
  rw [dist_pt, heq]
  exact Real.sqrt_le_iff.mpr ⟨by linarith only [hL, he], by
    linarith only [mul_le_mul_of_nonneg_right hL he, sq_nonneg e]⟩

private theorem port_dist (hh : 0 ≤ h) {x c : ℝ}
    (hc : c^2 ≤ 100) :
    dist (pt x 0) (pt x (c * h)) ≤ 10 * h := by
  rw [dist_pt]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by
    linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg h)]⟩

private theorem secant_four (hh2 : h^2 ≤ 1/100) :
    1 + 4 * h^2 ≤ secant (4*h) := by
  apply Real.le_sqrt_of_sq_le
  linarith only [sq_nonneg h, mul_le_mul_of_nonneg_right hh2 (sq_nonneg h)]

set_option maxHeartbeats 800000 in
theorem exists_good (hh : 0 ≤ h) (hh' : h ≤ 1/10)
    (hd : 0 ≤ d) (hd' : d ≤ 1/10) : ∃ g : Scene, g.Good h d := by
  let g : Scene := {
    o := pt 0 (-12*h)
    t := pt 4 0
    w := pt (-1) 0
    a := pt 2 0
    b := pt 3 0
    r := pt (3-d) (-4*d*h)
    u := pt 2 (-6*h)
    v := pt 3 (-3*h)
    p := pt 1 (-9*h)
  }
  have ot : dist g.o g.t = 4 * secant (3*h) := slope_dist (by norm_num) (by ring)
  have ou : dist g.o g.u = 2 * secant (3*h) := slope_dist (by norm_num) (by ring)
  have uv : dist g.u g.v = 1 * secant (3*h) := slope_dist (by norm_num) (by ring)
  have vt : dist g.v g.t = 1 * secant (3*h) := slope_dist (by norm_num) (by ring)
  have op : dist g.o g.p = 1 * secant (3*h) := slope_dist (by norm_num) (by ring)
  have pt' : dist g.p g.t = 3 * secant (3*h) := slope_dist (by norm_num) (by ring)
  have ob : dist g.o g.b = 3 * secant (4*h) := slope_dist (by norm_num) (by ring)
  have orb : dist g.o g.r = (3-d) * secant (4*h) :=
    slope_dist (by linarith only [hd']) (by ring)
  have rb : dist g.r g.b = d * secant (4*h) := slope_dist hd (by ring)
  have oa : dist g.o g.a = 2 * secant (6*h) := slope_dist (by norm_num) (by ring)
  have ar : dist g.a g.r ≤ 1 - d + 16*d^2*h^2 :=
    cap_dist (by linarith only [hd']) (by positivity) (by ring)
  have rt : dist g.r g.t ≤ 1 + d + 16*d^2*h^2 :=
    cap_dist (by linarith only [hd]) (by positivity) (by ring)
  have wo : dist g.w g.o = 1 * secant (12*h) := slope_dist (by norm_num) (by ring)
  have pa : dist g.p g.a = 1 * secant (9*h) := slope_dist (by norm_num) (by ring)
  have bt : dist g.b g.t = 1 := flat (by norm_num) (by ring)
  obtain ⟨h3, h3'⟩ := secant_bounds (3*h)
  have hn := sq_nonneg h
  have hh2 : h^2 ≤ 1/100 := by nlinarith only [hh, hh']
  have dh₁ := mul_nonneg hd hn
  have dh₂ := mul_le_mul_of_nonneg_right hd' hn
  have dh₃ := mul_le_mul_of_nonneg_right hd' dh₁
  refine ⟨g, {
    dist_ot_le := ?_
    dist_wt := flat (by norm_num) (by ring)
    dist_wa := flat (by norm_num) (by ring)
    dist_wb := flat (by norm_num) (by ring)
    dist_ab := flat (by norm_num) (by ring)
    dist_bt := bt
    dist_at := flat (by norm_num) (by ring)
    spine := by rw [ou, uv, vt, ot]; ring
    port_a := port_dist hh (by norm_num)
    port_b := port_dist hh (by norm_num)
    work := ?_
    split := by rw [orb, rb, ob]; ring
    gap := ?_
    detour := ?_
    op := by rw [op, one_mul]; exact h3
    rough := by rw [op, pt', ot]; ring
    rough_fee := ?_
  }⟩
  · linarith only [ot, h3', hh2]
  · rw [oa, rb, ot, bt]
    linarith only [h3, (secant_bounds (6*h)).2, ar,
      mul_le_mul_of_nonneg_left (secant_bounds (4*h)).2 hd, hn, dh₂, dh₃]
  · unfold wr wb perim3
    rw [orb, ob, bt]
    linarith only [mul_le_mul_of_nonneg_left (secant_four hh2) hd, rt, dh₁, dh₃]
  · linarith only [ar, rt, mul_nonneg (sq_nonneg d) hn]
  · rw [wo, op, pa]
    linarith only [(secant_bounds (12*h)).2, h3', (secant_bounds (9*h)).2, hn]

end Scene

end OAI.NumberTheory.Transcendence.Exponential.Braid
