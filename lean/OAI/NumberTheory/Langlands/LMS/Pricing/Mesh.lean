module

public import OAI.NumberTheory.Langlands.LMS.Orbit
public import OAI.NumberTheory.Langlands.LMS.SolarDefs

/-!
# The balance mesh

A comparison cost between row orbits: squared distance in a common row
where the points are determinate (centered up to a scalar) with equal rank.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Pricing

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C} {A B : Row C}

def Det (x : S A) := S.Centered (shift x (-rk x))

structure Pair (x y : S A) : Prop where
  left : Det x
  right : Det y
  rank : rk x = rk y

def spread (x : S A) : ℝ := dist (shift x (-rk x)) 0

def p (h : A.Same B) := A.dim / h.sum.dim

def q (h : A.Same B) := B.dim / h.sum.dim

theorem ppos (h : A.Same B) : 0 < p h := div_pos A.dim_pos h.sum.dim_pos

theorem qpos (h : A.Same B) : 0 < q h := div_pos B.dim_pos h.sum.dim_pos

theorem pq (h : A.Same B) : p h + q h = 1 := by
  unfold p q
  rw [← add_div, ← Row.dim_sum h, div_self h.sum.dim_ne_zero]

/-- The LMS facts used by the general pricing/balancing argument. -/
class Geometry (S : LMS C) : Prop where
  split {A : Row C} {x : S A} : S.Split x → Det x
  split_mul {A B : Row C} {x : S A} {y : S B} : S.Split x → S.Split y → S.Split (S.mul x y)
  scalar_rank {A : Row C} (r : ℝ) : rk (shift (0 : S A) r) = r
  mul {A B : Row C} {x : S A} {y : S B} : Det x → Det y → Det (S.mul x y)
  sum {A B : Row C} {x : S A} {y : S B} :
    Det x → Det y → ∀ h : A.Same B, Det (S.sum h x y)
  dist_act {A B : Row C} (e : Row.Iso A B) (x y : S A) :
    dist (S.act e x) (S.act e y) = dist x y
  dist_spec {A B : Row C} (x y : S A) (z : S B) :
    dist (S.mul x z) (S.mul y z) = dist x y
  mul_shift {A B : Row C} (x : S A) (y : S B) (t) :
    S.mul x (shift y t) = shift (S.mul x y) t
  dist_sum {A B : Row C} (h : Row.Same A B) (x x' : S A) (y y' : S B) :
    dist (S.sum h x y) (S.sum h x' y') ^ 2 =
      p h * dist x x' ^ 2 + q h * dist y y' ^ 2
  dist_mul {A B : Row C} {x x' : S A} (hx : Pair x x') (y y' : S B) :
    dist (S.mul x y) (S.mul x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2
  spread_zero (A : Row C) : spread (0 : S A) = 0
  spread_mul {A B : Row C} {x : S A} {y : S B} : S.Split x → S.Split y →
    spread (S.mul x y) ^ 2 = spread x ^ 2 + spread y ^ 2

def Near (u v : S.Orbit) (c : ℝ) : Prop :=
  ∃ D, ∃ x y : S D, S.orbit x = u ∧ S.orbit y = v ∧ Pair x y ∧ dist x y ^ 2 = c

variable {x x' : S A} {y y' : S B} {u v : S.Orbit} {c d : ℝ}

theorem Pair.near (hx : Pair x x') :
    Near (S.orbit x) (S.orbit x') (dist x x' ^ 2) :=
  ⟨_, _, _, rfl, rfl, hx, rfl⟩

theorem Det.near (hx : Det x) : Near (S.orbit x) (S.orbit x) 0 := by
  have h := Pair.near (x := x) (x' := x) ⟨hx, hx, rfl⟩
  rwa [dist_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h

theorem Pair.symm (hx : Pair x x') : Pair x' x :=
  ⟨hx.right, hx.left, hx.rank.symm⟩

variable [Geometry S]

theorem spread_act (e : A.Iso B) (x : S A) : spread (S.act e x) = spread x := by
  rw [spread, S.rk_act, ← S.act_shift, ← S.act_zero e, Geometry.dist_act]; rfl

theorem Pair.mul (hx : Pair x x') (hy : Pair y y') :
    Pair (S.mul x y) (S.mul x' y') :=
  ⟨Geometry.mul hx.left hy.left, Geometry.mul hx.right hy.right,
    by rw [S.rk_mul, S.rk_mul, hx.rank, hy.rank]⟩

theorem Pair.sum (hx : Pair x x') (hy : Pair y y') (h : A.Same B) :
    Pair (S.sum h x y) (S.sum h x' y') := by
  refine ⟨Geometry.sum hx.left hy.left h, Geometry.sum hx.right hy.right h, ?_⟩
  apply mul_left_cancel₀ h.sum.dim_ne_zero
  rw [S.rk_sum, S.rk_sum, hx.rank, hy.rank]

theorem Near.mul {w z} (h : Near u v c) (h' : Near w z d) :
    Near (u * w) (v * z) (c + d) := by
  obtain ⟨_, _, _, rfl, rfl, hx, rfl⟩ := h
  obtain ⟨_, y, y', rfl, rfl, hy, rfl⟩ := h'
  rw [← Geometry.dist_mul hx y y']
  exact (hx.mul hy).near

theorem Near.pow (h : Near u v c) (n : ℕ) : Near (u ^ n) (v ^ n) (n * c) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, Nat.cast_zero, zero_mul]
    exact (Geometry.split (.zero (1 : Row C))).near
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h

/-- Merge comparisons by direct sum, after distributing off a
(possibly different) tensor factor on each side. -/
theorem near_sum_mul (h : A.Same B)
    (hx : Near (S.orbit x * u) (S.orbit x' * v) c)
    (hy : Near (S.orbit y * u) (S.orbit y' * v) d) :
    Near (S.orbit (S.sum h x y) * u) (S.orbit (S.sum h x' y') * v)
      (p h * c + q h * d) := by
  cases u; rename_i D u
  cases v; rename_i E v
  obtain ⟨F, _, _, hx, hx', ha, rfl⟩ := hx
  obtain ⟨G, _, _, hy, hy', hb, rfl⟩ := hy
  rw [← S.orbit_mul] at hx hx' hy hy'
  obtain ⟨e, rfl⟩ := S.orbit_eq_iff.mp hx.symm
  obtain ⟨e', rfl⟩ := S.orbit_eq_iff.mp hx'.symm
  obtain ⟨f, rfl⟩ := S.orbit_eq_iff.mp hy.symm
  obtain ⟨f', rfl⟩ := S.orbit_eq_iff.mp hy'.symm
  let k : F.Same G := (h.mul .rfl).via e f
  refine ⟨_, _, _, ?_, ?_, ha.sum hb k, ?_⟩
  · rw [← S.act_sum e f (h.mul .rfl), S.orbit_act, ← S.act_sumMul h, S.orbit_act, S.orbit_mul]
  · rw [← S.act_sum e' f' (h.mul .rfl), S.orbit_act, ← S.act_sumMul h, S.orbit_act, S.orbit_mul]
  · rw [Geometry.dist_sum]
    unfold p q
    rw [Row.dim_sum, Row.dim_sum, ← e.dim_eq, ← f.dim_eq, Row.dim_mul, Row.dim_mul,
      ← add_mul, mul_div_mul_right _ _ D.dim_ne_zero, mul_div_mul_right _ _ D.dim_ne_zero]

end OAI.NumberTheory.Langlands.LMS.Pricing
