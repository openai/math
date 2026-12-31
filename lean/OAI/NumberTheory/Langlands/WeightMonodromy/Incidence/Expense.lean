module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Scale.Fit
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Upper

/-!
# The two terms in RR

On the high side, the horizontal mass times degree dominates.
On the low side, the vertical mass times width dominates.
We bound the secondary term at the scale of the error.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Real Restr

variable {s : Scale} {L : Type*} {Q : Side L}

namespace Scale

lemma Valid.vol_min (h : s.Valid) : exp (-2 * s.R) ≤ s.vol := by
  rw [show -2 * s.R = -s.R + -s.R by ring, exp_add]
  exact mul_le_mul h.H_min h.d_min (exp_pos _).le h.H_pos.le

lemma Valid.vol_max (h : s.Valid) : s.vol ≤ exp (2 * s.R) := by
  rw [two_mul, exp_add]
  exact mul_le_mul h.H_max h.d_max h.d_pos.le (exp_pos _).le

lemma order_max (h : s.Valid) {w t : ℝ} (ht : -s.R ≤ t)
    (hfit : w^2 * exp t ≤ s.τ * s.vol) :
    w ≤ exp (2 * s.R) := by
  refine le_of_sq_le_sq ?_ (exp_pos _).le
  apply le_of_mul_le_mul_right _ (exp_pos t)
  have e : s.τ * s.vol ≤ s.vol :=
    mul_le_of_le_one_left h.vol_pos.le (h.τ_tiny.trans (by norm_num))
  refine ((hfit.trans e).trans h.vol_max).trans ?_
  rw [sq, ← exp_add, ← exp_add, exp_le_exp]
  linarith only [ht, h.R_pos]

lemma High.ord_max (g : s.High Q) (h : s.Valid) : Q.highOrd s.H ≤ exp (2 * s.R) :=
  order_max h (g.lo.trans g.pos.lt.le) g.fit

lemma Low.ord_max (g : s.Low Q) (h : s.Valid) : Q.lowOrd s.d ≤ exp (2 * s.R) :=
  order_max h (g.lo.trans g.pos.lt.le) g.fit

lemma Valid.twice (h : s.Valid) : 2 * s.R ≤ exp s.R := by
  rw [← add_halves s.R, exp_add, add_halves]
  have t := add_one_le_exp (s.R / 2)
  have p : 0 ≤ s.R / 2 + 1 := by linarith only [h.one]
  refine le_trans ?_ (mul_self_le_mul_self p t)
  nlinarith only [sq_nonneg (s.R/2 - 1)]

variable [Finite L]

lemma High.ord_min (g : s.High Q) (h : s.Valid) : exp (-2 * s.R) ≤ Q.highOrd s.H := by
  rw [Side.highOrd, le_div_iff₀ g.horiz_pos]
  refine (mul_le_mul_of_nonneg_left (g.horiz.trans h.twice) (exp_pos _).le).trans ?_
  rw [← exp_add, show -2 * s.R + s.R = -s.R by ring]
  exact h.H_min

lemma Low.ord_min (g : s.Low Q) (h : s.Valid) : exp (-2 * s.R) ≤ Q.lowOrd s.d := by
  rw [Side.lowOrd, le_div_iff₀ g.vert_pos]
  have t := g.vert_lt_exp_hi.le.trans (exp_le_exp.mpr g.hi)
  refine (mul_le_mul_of_nonneg_left t (exp_pos _).le).trans ?_
  rw [← exp_add, show -2 * s.R + s.R = -s.R by ring]
  exact h.d_min

end Scale

section secondary

variable {ι : Type*} [Fintype ι] {U : Meshed L ι}

lemma Meshed.Good.sum_cost_le (h : U.Good) {w : ℝ} (hw : 0 ≤ w) (t : Finset U.Vert) :
    (∑ i ∈ t, U.cost w i) ≤ w * U.vert := by
  rw [← h.sum_cost]
  exact Finset.sum_le_univ_sum_of_nonneg (h.cost_nonneg hw)

lemma Meshed.Good.sum_breadth_le (h : U.Good) {w : ℝ} (hw : 0 ≤ w) (t : Finset U.Vert) :
    (∑ i ∈ t, U.breadth w i) ≤ w * U.horiz := by
  rw [← h.sum_breadth]
  exact Finset.sum_le_univ_sum_of_nonneg (h.breadth_nonneg hw)

variable [Finite L]

lemma Side.Good.cross_bound (h : Q.Good) {R : ℝ}
    (lo : -R ≤ Q.I.lo) (hi : Q.I.hi ≤ R) (w : ℝ) :
    (w * Q.horiz) * (w * Q.vert) ≤ 2 * R * w^2 * exp Q.I.hi := by
  have t := h.horiz_le
  rw [Seg.span] at t
  have q : Q.horiz ≤ 2 * R := by linarith only [lo, hi, t]
  calc
    _ = Q.vert * Q.horiz * w^2 := by ring
    _ ≤ exp Q.I.hi * (2 * R) * w^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul h.vert_lt_exp_hi.le q h.horiz_pos.le (exp_pos _).le
    _ = _ := by ring

end secondary

lemma Scale.Valid.inflate (h : s.Valid) {e : ℝ} (he : e ≤ 2) :
    exp (e * s.R) ≤ exp (100 * s.R) :=
  exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (he.trans (by norm_num)) h.R_pos.le)

variable {V A G L' ι : Type} [Fintype V] [Fintype A] [Fintype ι]
variable {C : Ac} [Abel C] [Measured C]
variable {D : Diagram C V A G} {W : World V A G} {lab : G → L'}
variable {x : A → ℝ} {a : V → ℝ} {t : V → ℝ} {U : Meshed L' ι}

namespace Upper

lemma joint (rr : Upper D W lab s.R) (h : s.Valid)
    (hx : width x = s.H) (ha : 0 ≤ W.degree a) (hd : W.degree a ≤ s.d)
    (ht : Affordable W s.R t)
    (g : U.toSide.Good) (lo : -s.R ≤ U.I.lo) (hi : U.I.hi ≤ s.R)
    (m : U.Quality s.R (1/16)) {w : ℝ} (w₀ : exp (-2 * s.R) ≤ w) (w₁ : w ≤ exp (2 * s.R))
    (b : Finset U.Vert) :
    (len C).sb (b.sup (vertex D W x a lab w U t)) ≤
      s.H * (∑ i ∈ b, U.cost w i) + W.degree a * (∑ i ∈ b, U.breadth w i)
        + s.R ^ 50 * w ^ 2 * exp U.I.hi := by
  have e : exp s.R ≤ exp (100 * s.R) := by
    simpa only [one_mul] using h.inflate (show (1 : ℝ) ≤ 2 by norm_num)
  have p : exp (-100 * s.R) ≤ w :=
    le_trans (exp_le_exp.mpr (by linarith only [h.R_pos])) w₀
  have r := rr (x := x) (by rw [hx]; exact h.H_pos.le) (by rw [hx]; exact h.H_max.trans e)
    (a := a) ha (hd.trans (h.d_max.trans e)) ht
    ((exp_pos _).le.trans p) (w₁.trans (h.inflate le_rfl)) g lo hi m b
  rwa [hx, max_eq_left p] at r

private lemma add_secondary (h : s.Valid) {x y w t : ℝ}
    (hy : y ≤ 2 * s.R * w^2 * exp t) :
    x + y + s.R^50 * w^2 * exp t ≤ x + s.R^52 * w^2 * exp t := by
  rw [add_assoc]
  gcongr x + ?_
  refine le_trans (add_le_add_left hy _) ?_
  rw [← add_mul, ← add_mul]
  gcongr
  · have e : s.R ≤ s.R ^ 50 := le_self_pow₀ h.one (by decide)
    calc
      _ ≤ s.R ^ 50 * 3 := by linarith only [e]
      _ ≤ s.R ^ 50 * s.R ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith only [h.large_1000]) (by positivity)
      _ = _ := by rw [← pow_add]

variable [Finite L']

lemma high (rr : Upper D W lab s.R) (h : s.Valid)
    (hx : width x = s.H) (ha : 0 ≤ W.degree a) (hd : W.degree a ≤ s.d)
    (ht : Affordable W s.R t)
    (g : s.High U.toSide) (m : U.Quality s.R (1/16)) (b : Finset U.Vert) :
    (len C).sb (b.sup (vertex D W x a lab (U.highOrd s.H) U t)) ≤
      W.degree a * (∑ i ∈ b, U.breadth (U.highOrd s.H) i)
        + s.R ^ 52 * (U.highOrd s.H)^2 * exp U.I.hi := by
  refine (rr.joint h hx ha hd ht g.toGood g.lo g.hi m (g.ord_min h) (g.ord_max h) b).trans ?_
  rw [add_comm (s.H * _)]
  apply add_secondary h
  have e := (m.good g.toGood).sum_cost_le (g.highOrd_pos h.H_pos).le b
  refine (mul_le_mul_of_nonneg_left e h.H_pos.le).trans ?_
  have c := g.toGood.cross_bound g.lo g.hi (U.highOrd s.H)
  rwa [g.highOrd_mul_horiz] at c

lemma low (rr : Upper D W lab s.R) (h : s.Valid)
    (hx : width x = s.H) (ha : 0 ≤ W.degree a) (hd : W.degree a ≤ s.d)
    (ht : Affordable W s.R t)
    (g : s.Low U.toSide) (m : U.Quality s.R (1/16)) (b : Finset U.Vert) :
    (len C).sb (b.sup (vertex D W x a lab (U.lowOrd s.d) U t)) ≤
      s.H * (∑ i ∈ b, U.cost (U.lowOrd s.d) i)
        + s.R ^ 52 * (U.lowOrd s.d)^2 * exp U.I.hi := by
  refine (rr.joint h hx ha hd ht g.toGood g.lo g.hi m (g.ord_min h) (g.ord_max h) b).trans ?_
  apply add_secondary h
  have e := (m.good g.toGood).sum_breadth_le (g.lowOrd_pos h.d_pos).le b
  refine (mul_le_mul_of_nonneg_left e ha).trans ?_
  have p := mul_nonneg (g.lowOrd_pos h.d_pos).le g.horiz_pos.le
  refine (mul_le_mul_of_nonneg_right hd p).trans ?_
  rw [mul_comm s.d]
  have c := g.toGood.cross_bound g.lo g.hi (U.lowOrd s.d)
  rwa [g.lowOrd_mul_vert] at c

end Upper
end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
