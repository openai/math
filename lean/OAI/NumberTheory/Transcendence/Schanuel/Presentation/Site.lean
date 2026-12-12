module

public import OAI.NumberTheory.Transcendence.Tensor.Flat.Defs
import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry

/-!
Sites on the thermal wall and far horizontal hubs (§B).
We use the existing Gaussian width lemmas (`Tensor.Flat.Geometry`)
to compute the width contribution to a hub asymptotic.
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation
open Tensor Flat Filter Topology
open scoped RealInnerProductSpace

/-- Location by physical planar coordinates. -/
def loc (x y : ℝ) : Plane := !₂[x, y]

def wall (y : ℝ) : Plane := loc 0 y

inductive Side
| east
| west
deriving DecidableEq, Repr

def Side.flip : Side → Side
| east => west
| west => east

def Side.sign : Side → ℝ
| east => 1
| west => -1

/-- A hub on horizontal axis. -/
def Side.hub (s : Side) (h : ℝ) : Plane := loc (s.sign * h) 0

@[simp] theorem loc_x (x y : ℝ) : loc x y 0 = x := by simp [loc]
@[simp] theorem loc_y (x y : ℝ) : loc x y 1 = y := by simp [loc]

@[simp] theorem wall_x (y : ℝ) : wall y 0 = 0 := loc_x _ _
@[simp] theorem wall_y (y : ℝ) : wall y 1 = y := loc_y _ _

@[simp] theorem loc_zero : loc 0 0 = 0 := by ext i; fin_cases i <;> simp
@[simp] theorem wall_zero : wall 0 = 0 := loc_zero

theorem ext_loc (g : Plane) : loc (g 0) (g 1) = g := by ext i; fin_cases i <;> simp

theorem inner_loc (x y : ℝ) (g : Plane) :
    ⟪loc x y, g⟫ = x * g 0 + y * g 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem dist_loc_sq (x y x' y' : ℝ) :
    dist (loc x y) (loc x' y') ^ 2 = (x - x') ^ 2 + (y - y') ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]

theorem dist_loc (x y x' y' : ℝ) :
    dist (loc x y) (loc x' y') = Real.sqrt ((x - x') ^ 2 + (y - y') ^ 2) := by
  rw [← dist_loc_sq, Real.sqrt_sq dist_nonneg]

theorem dist_wall (y y' : ℝ) :
    dist (wall y) (wall y') = |y - y'| := by
  simp [wall, dist_loc, Real.sqrt_sq_eq_abs]

theorem wall_injective : Function.Injective wall :=
  Function.LeftInverse.injective (g := fun p => p 1) fun _ => wall_y _

namespace Side
variable (s : Side)

@[simp] theorem sign_east : east.sign = 1 := rfl
@[simp] theorem sign_west : west.sign = -1 := rfl
@[simp] theorem flip_flip : s.flip.flip = s := by cases s <;> rfl
@[simp] theorem sign_flip : s.flip.sign = -s.sign := by cases s <;> simp [flip]
@[simp] theorem abs_sign : |s.sign| = 1 := by cases s <;> simp
@[simp] theorem sq_sign : s.sign ^ 2 = 1 := by cases s <;> simp

@[simp] theorem hub_x (h : ℝ) : s.hub h 0 = s.sign * h := loc_x _ _
@[simp] theorem hub_y (h : ℝ) : s.hub h 1 = 0 := loc_y _ _
@[simp] theorem hub_zero : s.hub 0 = 0 := by simp [hub]

theorem flip_hub (h : ℝ) : s.flip.hub h = s.hub (-h) := by
  simp [hub]

theorem dist_hub (h h' : ℝ) :
    dist (s.hub h) (s.hub h') = |h - h'| := by
  simp [hub, dist_loc, ← mul_sub, mul_pow, Real.sqrt_sq_eq_abs]

theorem hub_ne_wall {h : ℝ} (hh : h ≠ 0) (y : ℝ) :
    s.hub h ≠ wall y := by
  intro e
  have t := congrArg (fun p : Plane => p 0) e
  cases s <;> simp [hh] at t

theorem hub_ne_flip {h : ℝ} (hh : h ≠ 0) :
    s.hub h ≠ s.flip.hub h := by
  rw [← dist_ne_zero, flip_hub, dist_hub]
  simpa [← two_mul] using hh

/-- Hub distance to a fixed location with horizontal coordinate `sign * x`. -/
theorem dist_hub_loc (h x y : ℝ) :
    dist (s.hub h) (loc (s.sign * x) y) = Real.sqrt ((h - x) ^ 2 + y ^ 2) := by
  simp [hub, dist_loc, ← mul_sub, mul_pow]

theorem dist_hub_wall (h y : ℝ) :
    dist (s.hub h) (wall y) = Real.sqrt (h ^ 2 + y ^ 2) := by
  simpa [wall] using s.dist_hub_loc h 0 y

theorem tends_sq (y : ℝ) :
    Tendsto (fun h : ℝ => Real.sqrt (h ^ 2 + y ^ 2) - h) atTop (𝓝 0) := by
  have hplus : Tendsto (fun h : ℝ => Real.sqrt (h ^ 2 + y ^ 2) + h) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left (Real.sqrt_nonneg _)) tendsto_id
  apply (tendsto_const_nhds (x := y ^ 2) |>.div_atTop hplus).congr'
  filter_upwards [eventually_gt_atTop 0] with h hh
  rw [div_eq_iff (by positivity), mul_comm, ← sq_sub_sq, Real.sq_sqrt (by positivity)]
  ring

theorem tends_hub_wall (y : ℝ) :
    Tendsto (fun h => dist (s.hub h) (wall y) - h) atTop (𝓝 0) := by
  simpa [dist_hub_wall] using tends_sq y

theorem tends_hub_loc (x y : ℝ) :
    Tendsto (fun h => dist (s.hub h) (loc (s.sign * x) y) - (h - x)) atTop (𝓝 0) := by
  simp_rw [dist_hub_loc]
  exact (tends_sq y).comp (tendsto_atTop_add_const_right _ (-x) tendsto_id)

end Side

section
variable {s : Finset ℝ}

private theorem support_wall (hs : s.Nonempty) :
    Cap.support (s.image wall) =
      Cap.support {wall (s.min' hs), wall (s.max' hs)} := by
  funext g
  rw [Cap.ins (Finset.singleton_nonempty _), Cap.support_one]
  apply le_antisymm
  · rw [Cap.support, dite_eq_left (hs.image _)]
    apply Finset.sup'_le
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨y, hy, rfl⟩
    simp only [wall, inner_loc, zero_mul, zero_add]
    rcases le_total 0 (g 1) with h | h
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_right (s.le_max' y hy) h)
    · exact le_max_of_le_left (mul_le_mul_of_nonpos_right (s.min'_le y hy) h)
  · exact max_le (Cap.le_support (Finset.mem_image_of_mem _ (s.min'_mem hs)) _)
      (Cap.le_support (Finset.mem_image_of_mem _ (s.max'_mem hs)) _)

theorem width_wall (hs : s.Nonempty) :
    width (s.image wall) = s.max' hs - s.min' hs := by
  rw [Cap.width_eq, support_wall hs, ← Cap.width_eq,
      Cap.width_pair, dist_comm, dist_wall]
  exact abs_of_nonneg (sub_nonneg.mpr (s.le_max' _ (s.min'_mem _)))

theorem width_wall_nonneg : 0 ≤ width (s.image wall) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [width]
  rw [width_wall hs]
  exact sub_nonneg.mpr (s.le_max' _ (s.min'_mem _))

theorem width_wall_le {a b : ℝ} (hab : a ≤ b)
    (h : ∀ y ∈ s, y ∈ Set.Icc a b) : width (s.image wall) ≤ b - a := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [width, hab]
  rw [width_wall hs]
  exact sub_le_sub (h _ (s.max'_mem _)).2 (h _ (s.min'_mem _)).1

theorem width_wall_le_twice {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ y ∈ s, |y| ≤ r) : width (s.image wall) ≤ 2 * r := by
  rw [two_mul, ← sub_neg_eq_add]
  exact width_wall_le (by linarith) (fun y hy => abs_le.mp (h y hy))

theorem width_insert_wall (hs : s.Nonempty) (p : Plane) :
    width (insert p (s.image wall)) =
      (dist p (wall (s.min' hs)) + width (s.image wall) +
       dist p (wall (s.max' hs))) / 2 := by
  have e : Cap.support (insert p (s.image wall)) =
      Cap.support {p, wall (s.min' hs), wall (s.max' hs)} := by
    funext
    rw [Cap.ins (hs.image _), Cap.ins (Finset.insert_nonempty ..), support_wall hs]
  rw [Cap.width_eq, e, ← Cap.width_eq, Cap.width_triangle,
      perim3, Cap.width_eq, support_wall hs, ← Cap.width_eq,
      Cap.width_pair, dist_comm _ p]

/-- Width with hub = h + half width of segment + o(1). -/
theorem Side.tends_hub_width (side : Side) (hs : s.Nonempty) :
    Tendsto (fun h => width (insert (side.hub h) (s.image wall)) - h)
      atTop (𝓝 (width (s.image wall) / 2)) := by
  have t := ((((side.tends_hub_wall (s.min' hs)).add_const
    (width (s.image wall))).add (side.tends_hub_wall (s.max' hs))).div_const 2)
  rw [zero_add, add_zero] at t
  exact t.congr (fun h => by rw [width_insert_wall hs]; ring)

/-- Nonnegativity in this layout, also at short hubs. -/
theorem width_insert_wall_nonneg (hs : s.Nonempty) (p : Plane) :
    0 ≤ width (insert p (s.image wall)) := by
  have h : 0 ≤ width (s.image wall) := width_wall_nonneg
  rw [width_insert_wall hs]; positivity

theorem Side.dist_hub_wall_le (side : Side) (h y : ℝ) :
    dist (side.hub h) (wall y) ≤ |h| + |y| := by
  calc dist (side.hub h) (wall y)
      ≤ dist (side.hub h) (side.hub 0) + dist (side.hub 0) (wall y) := dist_triangle ..
    _ = |h| + |y| := by rw [side.dist_hub, side.dist_hub_wall]; simp [Real.sqrt_sq_eq_abs]

theorem Side.width_hub_le (side : Side) (h : ℝ) (hs : s.Nonempty)
    {r : ℝ} (hr : ∀ y ∈ s, |y| ≤ r) :
    width (insert (side.hub h) (s.image wall)) ≤ |h| + 2 * r := by
  rw [width_insert_wall hs]
  have a := hr _ (s.min'_mem hs)
  have b := hr _ (s.max'_mem hs)
  have hn := (abs_nonneg _).trans a
  linarith [side.dist_hub_wall_le h (s.min' hs), side.dist_hub_wall_le h (s.max' hs),
    width_wall_le_twice hn hr]

end

end OAI.NumberTheory.Transcendence.Schanuel.Presentation
