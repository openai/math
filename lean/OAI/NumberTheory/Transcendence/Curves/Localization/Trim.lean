module

public import OAI.NumberTheory.Transcendence.Curves.Localization.Weight
public import OAI.NumberTheory.Transcendence.Curves.Localization.Cauchy

/-!
# The trimmed region and estimates for polynomialization

Use circular contours at radii exp(T), exp(-T), and a projecting
disc as constructed in `Weight` for the region with these radii relaxed
by a factor two. This ensures path complexity and growth can later
be controlled. Here we check the weight estimates are still good on
the contours themselves: given a pushforward with suitable cost bound,
we can polynomialize it.
-/

noncomputable section

open Set Metric
open Real (exp)

namespace OAI.NumberTheory.Transcendence.Curves.Kernel.Trim

open CircleCycle Poincare

/-! ## Scales -/

/-- Our numerical setup. B and T are intermediate scales. -/
public structure Plan (A : Finset ℂ) (R X : ℝ) (h : ℕ) (B T : ℝ) : Prop where
  geo : Geometry A R
  X1 : 1 ≤ X
  four : 4 ≤ h
  Bdef : B = R ^ 6
  Tdef : T = B ^ 3 * X

variable {A : Finset ℂ} {R X B T : ℝ} {h : ℕ}

namespace Plan

variable (P : Plan A R X h B T)

include P

public lemma Xp : 0 < X := one_pos.trans_le P.X1

public lemma h1 : (1:ℝ) ≤ h := by exact_mod_cast show 1 ≤ h from (by have := P.four; omega)

public lemma hp : (0:ℝ) < h := one_pos.trans_le P.h1

public lemma B_big : 100000 * R ^ 2 ≤ B := by
  rw [P.Bdef, show R ^ 6 = R ^ 4 * R ^ 2 by ring]
  gcongr
  exact le_trans (by norm_num : (100000:ℝ) ≤ 100 ^ 4)
    (pow_le_pow_left₀ (by norm_num) P.geo.large 4)

public lemma B_lin : 100000 * R ≤ B :=
  le_trans (by gcongr; exact le_self_pow₀ P.geo.one_le (by decide)) P.B_big

public lemma B_large : 100000 ≤ B := by linarith [P.B_lin, P.geo.one_le]

public lemma B1 : 1 ≤ B := by linarith [P.B_large]

public lemma Bp : 0 < B := one_pos.trans_le P.B1

public lemma T_sq : 100 * B ^ 2 ≤ T := calc
  _ ≤ B * B ^ 2 := by gcongr; linarith [P.B_large]
  _ ≤ T := by
    rw [P.Tdef, ← pow_succ']
    exact le_mul_of_one_le_right (by have := P.Bp; positivity) P.X1

public lemma T_lin : 100 * B ≤ T :=
  le_trans (by gcongr; exact le_self_pow₀ P.B1 (by decide)) P.T_sq

public lemma T_X : 100 * X ≤ T := by
  rw [P.Tdef]
  have := P.Xp
  gcongr
  exact le_trans (by linarith [P.B_large]) (le_self_pow₀ P.B1 (by decide))

public lemma T1 : 1 ≤ T := by linarith [P.T_X, P.X1]

public lemma Tp : 0 < T := one_pos.trans_le P.T1

public lemma budget (k : ℕ) (hk : k ≤ 30) : B ^ k ≤ overhead R := by
  rw [P.Bdef, ← pow_mul]
  exact pow_le_pow_right₀ P.geo.one_le (by omega)

public lemma budget_lin : 2 * B ≤ overhead R :=
  le_trans (by
    rw [sq]
    have := P.Bp
    gcongr; linarith [P.B_large]) (P.budget 2 (by decide))

public lemma budget_T : 2 * T ≤ overhead R * X := by
  rw [P.Tdef, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (P.budget 4 (by decide))) P.Xp.le
  rw [pow_succ' B 3]
  have := P.Bp
  gcongr; linarith [P.B_large]

private lemma outer_large : 100 * R ≤ exp T := by
  linarith [Real.add_one_le_exp T, P.T_lin, P.B_lin, P.geo.one_le]

private lemma inner_small : exp (-T) ≤ (1 / R) / 100 := by
  rw [Real.exp_neg, div_div, mul_comm, ← one_div]
  have := P.geo.pos
  exact one_div_le_one_div_of_le (by positivity) P.outer_large

private lemma inner_one : exp (-T) ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr P.Tp.le)

end Plan

/-! ## Domain -/

/-- Trimmed region. -/
@[expose] public def domain (A : Finset ℂ) (R T : ℝ) : Set ℂ :=
  {z | ‖z‖ < 2 * exp T ∧ ∀ a ∈ holes A R, exp (-T) / 2 < dist z a}

namespace Plan

variable (P : Plan A R X h B T) {z : ℂ}

include P

public lemma region : Region A R (domain A R T) where
  geo := P.geo
  open_target := by
    unfold domain
    rw [ofPred_and, ofPred_forall]
    -- finite indexed holes
    refine (isOpen_lt continuous_norm continuous_const).inter ?_
    simp only [ofPred_forall]
    exact isOpen_biInter_finset fun a _ => isOpen_lt continuous_const (continuous_id.dist continuous_const)
  sub z hz ha := (hz.2 z ha).not_ge (by rw [dist_self]; positivity)
  margin := by
    intro y hy z hz
    have hz' : dist (y : ℂ) z < (1/R)/2 := by
      rw [dist_comm]
      refine (mem_ball.mp hz).trans_le ?_
      rw [div_div, sq]
      have := P.geo.pos
      gcongr; linarith [P.geo.large]
    constructor
    · have h := (div_le_one P.geo.pos).mpr P.geo.one_le
      rw [dist_comm, dist_eq_norm] at hz'
      linarith [norm_le_norm_sub_add z (y : ℂ), hy.norm_le, P.outer_large, P.geo.one_le]
    · intro a ha
      linarith [P.inner_small, Real.exp_pos (-T), dist_triangle (y : ℂ) z a, core_sep P.geo hy ha]

private lemma margin (hn : ‖z‖ ≤ exp T)
    (hd : ∀ a ∈ holes A R, exp (-T) ≤ dist z a) :
    ball z (exp (-T) / 2) ⊆ domain A R T := by
  intro w hw
  rw [mem_ball] at hw
  constructor
  · rw [dist_eq_norm] at hw
    linarith [norm_le_norm_sub_add w z, P.inner_one, Real.add_one_le_exp T, P.Tp]
  · intro a ha
    rw [dist_comm] at hw
    linarith [dist_triangle z w a, hd a ha]

private lemma exp_two : 4 * exp T ≤ exp (2 * T) := by
  rw [two_mul, Real.exp_add]
  gcongr
  linarith [P.outer_large, P.geo.one_le]

public lemma domain_dist (hz : z ∈ domain A R T) {a : ℂ} (ha : a ∈ A) :
    exp (-(2*T)) ≤ dist z a ∧ dist z a ≤ exp (2*T) := by
  constructor
  · refine le_trans ?_ (hz.2 a (holes_sub _ _ ha)).le
    rw [Real.exp_neg, Real.exp_neg, ← one_div, ← one_div, div_div]
    gcongr
    linarith [P.exp_two, Real.exp_pos T]
  · exact (dist_le_norm_add_norm ..).trans (by
      linarith [hz.1, P.outer_large, P.exp_two, P.geo.norm_le ha, P.geo.one_le])

public lemma test_in {y : U A} (hy : (y : ℂ) ∈ domain A R T) :
    InCore (testRadius R X) y where
  norm_le := le_trans (by linarith [P.exp_two, hy.1, Real.exp_pos T])
    (Real.exp_le_exp.mpr P.budget_T)
  le_dist ha := by
    rw [testRadius, one_div, ← Real.exp_neg]
    exact (Real.exp_le_exp.mpr (neg_le_neg P.budget_T)).trans (P.domain_dist hy ha).1

public lemma core_sub :
    core A R ⊆ core A (testRadius R X) :=
  core_mono P.geo.pos (testRadius_ge P.geo.one_le P.X1)

end Plan

/-! ## Contours -/

private abbrev Circles (A : Finset ℂ) (R : ℝ) := Option (holes A R)

private def curve (T : ℝ) : Circles A R → Loop
  | none => ⟨0, exp T, Real.exp_pos _⟩
  | some a => ⟨a, exp (-T), Real.exp_pos _⟩

private def sign : Circles A R → ℂ
  | none => 1
  | some _ => -1

namespace Plan

variable (P : Plan A R X h B T) {z : ℂ} {a : ℂ}

include P

private lemma near_hole_norm (ha : a ∈ holes A R) (hz : dist z a ≤ exp (-T)) :
    ‖z‖ ≤ 3 * R := by
  rw [dist_eq_norm] at hz
  linarith [norm_le_norm_sub_add z a, P.inner_one, holes_norm P.geo ha, P.geo.one_le]

private lemma near_hole_inside (ha : a ∈ holes A R) (hz : dist z a ≤ exp (-T)) :
    ‖z‖ < exp T := by
  linarith [P.near_hole_norm ha hz, P.outer_large, P.geo.one_le]

private lemma near_hole_unique (ha : a ∈ holes A R) (hz : dist z a ≤ exp (-T))
    {b : ℂ} (hb : b ∈ holes A R) (hne : b ≠ a) : exp (-T) < dist z b := by
  have sep := holes_sep P.geo hb ha hne
  rw [show (4:ℝ)/R = 4 * (1/R) by ring] at sep
  linarith [P.inner_small, dist_triangle b z a, dist_comm b z, Real.exp_pos (-T)]

private lemma curve_margin (i : Circles A R) (hz : z ∈ (curve T i).rim) :
    ball z (exp (-T) / 2) ⊆ domain A R T := by
  cases i with
  | none =>
    have eq : ‖z‖ = exp T := mem_sphere_zero_iff_norm.mp hz
    exact P.margin eq.le (fun a ha => le_of_not_gt
      (fun bad => (P.near_hole_inside ha bad.le).ne eq))
  | some a =>
    have eq : dist z a = exp (-T) := hz
    refine P.margin (P.near_hole_inside a.prop eq.le).le (fun b hb => ?_)
    rcases eq_or_ne b a.val with rfl | hne
    · exact eq.ge
    exact (P.near_hole_unique a.prop eq.le hb hne).le

omit P in
private lemma index_far (hd : ∀ a ∈ holes A R, exp (-T) ≤ dist z a) :
    ∑ i : Circles A R, sign i * (curve T i).ind z = if ‖z‖ < exp T then 1 else 0 := by
  rw [Fintype.sum_option, Finset.sum_eq_zero]
  · simp [curve, sign, Loop.ind]
  · intro a _
    simp [curve, Loop.ind, (hd a a.prop).not_gt]

private lemma cycle : Cycle (domain A R T) (curve T : Circles A R → _) sign where
  op := P.region.open_target
  sub i _ hz := P.curve_margin i hz (mem_ball_self (by positivity))
  norm i := by cases i <;> simp [sign]
  vanishing z hz := by
    by_cases hd : ∀ a ∈ holes A R, exp (-T) ≤ dist z a
    · rw [index_far hd, ite_eq_right]
      intro bad
      exact hz (P.margin bad.le hd (mem_ball_self (by positivity)))
    push Not at hd
    obtain ⟨a, ha, bad⟩ := hd
    rw [Fintype.sum_option, Finset.sum_eq_single_of_mem (⟨a,ha⟩ : holes A R) (Finset.mem_univ _)]
    · simp [curve, sign, Loop.ind, bad, P.near_hole_inside ha bad.le]
    · intro b _ hne
      have hb := P.near_hole_unique ha bad.le b.prop (fun e => hne (Subtype.ext e))
      simp [curve, Loop.ind, hb.not_gt]

private lemma inside (y : U A) (hy : InCore R y) :
    Inside (curve T : Circles A R → _) sign y := by
  have lt : ‖(y : ℂ)‖ < exp T := by linarith [hy.norm_le, P.outer_large, P.geo.one_le]
  have hd (a) (ha : a ∈ holes A R) : exp (-T) < dist (y : ℂ) a := by
    linarith [P.inner_small, core_sep P.geo hy ha, Real.exp_pos (-T)]
  constructor
  · rintro (_|a) hbad
    · exact lt.ne (mem_sphere_zero_iff_norm.mp hbad)
    · exact (hd a a.prop).ne' hbad
  · rw [index_far (fun a ha => (hd a ha).le), ite_eq_left lt]

private lemma circles_card : (Fintype.card (Circles A R) : ℝ) ≤ exp (T * h) := by
  rw [Fintype.card_option, Fintype.card_coe, Nat.cast_add, Nat.cast_one]
  refine le_trans ?_ (Real.exp_le_exp.mpr (le_mul_of_one_le_right P.Tp.le P.h1))
  have : ((holes A R).card : ℝ) ≤ A.card + 2 := by exact_mod_cast holes_card A R
  linarith [P.outer_large, P.geo.card_le, P.geo.one_le]

/-! ## Mass bounds -/

public lemma core_cost :
    (R ^ (110 * (A.card + 2))) ^ h ≤ exp (B * h) := by
  have Rp := P.geo.pos
  rw [mul_comm B, Real.exp_nat_mul]
  gcongr
  calc
    _ ≤ exp R ^ (110 * (A.card + 2)) := by gcongr; linarith [Real.add_one_le_exp R]
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      push_cast
      have : (A.card : ℝ) + 2 ≤ 2 * R := by linarith [P.geo.card_le, P.geo.large]
      linarith [mul_le_mul_of_nonneg_right this Rp.le, P.B_big, sq_nonneg R]

variable {x : U A} (D : Model (domain A R T) R h x)

public lemma core_total {y : U A} (hy : InCore R y) : D.total y ≤ exp (B * h) :=
  (D.total_core hy).trans P.core_cost

private lemma curve_total (i : Circles A R) (hz : z ∈ (curve T i).rim)
    {u d C : ℝ} (hu : 0 ≤ u) (hR : R ≤ exp u) (hzu : ‖z‖ ≤ exp u)
    (hd : Decay A R z (exp d))
    (hc : 200 * R * u + 20 * d + 2 * T ≤ C) :
    D.total z ≤ exp (C * h) := by
  have r : exp (-(2*T)) ≤ exp (-T) / 2 := by
    rw [Real.exp_neg, Real.exp_neg, ← one_div, ← one_div, div_div]
    gcongr; linarith [P.exp_two, Real.exp_pos T]
  refine (D.total_bound (Real.exp_pos _)
    ((ball_subset_ball r).trans (P.curve_margin i hz)) hR hzu hd).trans ?_
  rw [mul_comm C, Real.exp_nat_mul, ← Real.exp_nat_mul u, ← Real.exp_nat_mul d,
    ← Real.exp_add, ← Real.exp_sub, sub_neg_eq_add]
  push_cast
  gcongr
  refine le_trans ?_ hc
  gcongr ?_ * _ + _ + _
  linarith [P.geo.card_le, P.geo.large]

private lemma outer_total
    (hz : z ∈ (curve T (none : Circles A R)).rim) :
    D.total z ≤ exp (B / 10 * T * h) := by
  refine P.curve_total D _ hz P.Tp.le (by linarith [P.outer_large, P.geo.pos])
    (mem_sphere_zero_iff_norm.mp hz).le (.inl Real.exp_zero) ?_
  have : 200 * R + 2 ≤ B / 10 := by linarith [P.B_lin, P.geo.one_le]
  linarith [mul_le_mul_of_nonneg_right this P.Tp.le]

private lemma inner_total (a : holes A R) (hz : z ∈ (curve T (some a)).rim) :
    D.total z ≤ exp (-16 * T * h) := by
  have dz : dist z a = exp (-T) := hz
  have hR : 3 * R ≤ exp (3 * R) := by linarith [Real.add_one_le_exp (3*R)]
  refine P.curve_total D _ hz (by linarith [P.geo.pos]) (by linarith [P.geo.pos])
    ((P.near_hole_norm a.prop dz.le).trans hR) (.inr ⟨a,a.prop,dz.symm⟩) ?_
  linarith [P.T_lin, P.B_big, sq_nonneg R]

/-! ## Contour cost bounds -/

variable {b y : U A}

private lemma outer_sep (hb : (b : ℂ) ∈ (curve T (none : Circles A R)).rim)
    (hy : InCore R y) :
    exp T / 2 ≤ dist b y := by
  have hn : ‖(b : ℂ)‖ = exp T := mem_sphere_zero_iff_norm.mp hb
  rw [Subtype.dist_eq, dist_eq_norm]
  linarith [norm_le_norm_sub_add (b : ℂ) y, hy.norm_le, P.outer_large, P.geo.pos]

private lemma inner_sep (a : holes A R) (hb : (b : ℂ) ∈ (curve T (some a)).rim)
    (hy : InCore R y) :
    (1 / R) / 2 ≤ dist b y := by
  have hd : dist (b : ℂ) a = exp (-T) := hb
  rw [dist_comm, Subtype.dist_eq]
  linarith [dist_triangle (y : ℂ) b a, core_sep P.geo hy a.prop,
    P.inner_small, Real.exp_pos (-T)]

private lemma radius_cost (i : Circles A R) (hb : (b : ℂ) ∈ (curve T i).rim)
    (hy : InCore R y) :
    (curve T i).r / dist b y ≤ exp (T * h) := by
  have lo : (curve T i).r / 2 ≤ dist b y := by
    cases i with
    | none => exact P.outer_sep hb hy
    | some a =>
      change exp (-T)/2 ≤ _
      linarith [P.inner_sep a hb hy, P.inner_small, Real.exp_pos (-T)]
  refine le_trans (b := 2) ?_ ?_
  · rw [div_le_iff₀ (lt_of_lt_of_le (half_pos (curve T i).pos) lo)]; linarith
  · linarith [one_le_mul_of_one_le_of_one_le P.T1 P.h1, Real.add_one_le_exp (T * h)]

private lemma ratio_cost {m : ℕ}
    (ml : B * h ≤ m) (mu : (m:ℝ) ≤ 2 * B * h)
    (i : Circles A R) (hb : (b : ℂ) ∈ (curve T i).rim)
    (hy : InCore R y) :
    (dist y x / dist b x) ^ m * D.total b ≤ exp (-8 * T * h) := by
  have dy : dist y x ≤ 2 * R := by
    rw [Subtype.dist_eq, two_mul]
    exact (dist_le_norm_add_norm ..).trans (add_le_add hy.norm_le D.core_x.norm_le)
  cases i with
  | none =>
    have Rp := P.geo.pos
    have ratio : dist y x / dist b x ≤ exp (-(T/2)) := calc
      _ ≤ (2 * R) / (exp T / 2) := by gcongr; exact P.outer_sep hb D.core_x
      _ ≤ _ := by
        rw [div_le_iff₀ (by positivity), ← mul_div_assoc, ← Real.exp_add]
        linarith [Real.add_one_le_exp (-(T/2) + T), P.T_lin, P.B_lin, P.geo.pos]
    refine le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) ratio m)
      (P.outer_total D hb) (D.total_nonneg _) (by positivity)) ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    have b20 : 20 ≤ B := by linarith [P.B_large]
    linarith [mul_le_mul_of_nonneg_right ml P.Tp.le,
      mul_le_mul_of_nonneg_right b20 (mul_nonneg P.Tp.le P.hp.le)]
  | some a =>
    have Rp := P.geo.pos
    have ratio : dist y x / dist b x ≤ exp B := calc
      _ ≤ (2 * R) / ((1/R) / 2) := by gcongr; exact P.inner_sep a hb D.core_x
      _ = 4 * R ^ 2 := by field_simp; ring
      _ ≤ _ := by linarith [Real.add_one_le_exp B, P.B_big, sq_nonneg R]
    refine le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) ratio m)
      (P.inner_total D a hb) (D.total_nonneg _) (by positivity)) ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right mu P.Bp.le,
      mul_le_mul_of_nonneg_right P.T_sq P.hp.le, mul_nonneg P.Tp.le P.hp.le]

/-- Polynomialize with exponentially small error, assuming suitable
bound in terms of the total mass. -/
public theorem polynomialize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {N : U A → Seminorm ℂ E}
    (extn : Extends (core A (testRadius R X)) N h (exp (X * h)))
    {F : ℂ → E} (hf : DifferentiableOn ℂ F (domain A R T))
    (bound : ∀ y, N y (F y) ≤ D.total y * exp (2 * X * h)) :
    ∃ Q, Poly ⌈overhead R * h⌉₊ Q ∧ Q x = F x ∧
      ∀ y, InCore R y → N y (F y - Q y) ≤ exp (-3 * T * h) := by
  let m := ⌈B * h⌉₊
  have ml : B * h ≤ m := Nat.le_ceil _
  have one := one_le_mul_of_one_le_of_one_le P.B1 P.h1
  have mu : (m:ℝ) ≤ B * h + 1 := Nat.ceil_lt_add_one (zero_le_one.trans one) |>.le
  have mp : 0 < m := Nat.cast_pos.mp (lt_of_lt_of_le one_pos (one.trans ml))
  obtain ⟨Q,hQ,hQx,error⟩ := P.cycle.interpolate hf mp (Real.exp_pos (-4 * T * h)).le
    extn P.core_sub D.core_x
    (fun z hz => ⟨⟨z,P.region.subU hz⟩, P.test_in hz, rfl⟩) P.inside (by
      intro i b hb y hy
      let q := (dist y x / dist b x) ^ m
      have qp : 0 ≤ q := by unfold q; positivity
      have rc := P.radius_cost i hb hy
      have pos := apply_nonneg (N b) (F b)
      calc
        _ ≤ exp (T * h) * (q * (exp (X*h) * (D.total b * exp (2 * X * h)))) := by
          gcongr
          exact bound b
        _ = exp (T * h) * exp (X*h) * exp (2 * X * h) * (q * D.total b) := by ring
        _ ≤ exp (T * h) * exp (X*h) * exp (2 * X * h) * exp (-8 * T * h) := by
          gcongr; exact P.ratio_cost D ml (by linarith) i hb hy
        _ ≤ _ := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
          have : X ≤ T := by linarith [P.T_X, P.Xp]
          linarith [mul_le_mul_of_nonneg_right this P.hp.le])
  · refine ⟨Q, hQ.mono ?_, hQx, fun y hy => (error y hy).trans ?_⟩
    · refine Nat.cast_le.mp (le_trans ?_ (Nat.le_ceil _))
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      linarith [mul_le_mul_of_nonneg_right P.budget_lin P.hp.le,
        le_mul_of_one_le_left P.hp.le P.B1]
    · refine (mul_le_mul_of_nonneg_right P.circles_card (by positivity)).trans ?_
      rw [← Real.exp_add, Real.exp_le_exp]; exact le_of_eq (by ring)

end Plan

end OAI.NumberTheory.Transcendence.Curves.Kernel.Trim
