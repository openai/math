module

public import OAI.NumberTheory.Langlands.Price.Pivot.PivotDrive
import OAI.NumberTheory.Langlands.Price.TriBound
import OAI.NumberTheory.Langlands.Price.Pivot.PivotBarrier

/-!
# The interior pivot estimate
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Price.Pivot

open Polynomial Metric
open Complex (I)

private def obstacle (K j : ℝ) (u : ℂ) (p : ℂ[X]) : ℂ[X] :=
  C (1-u)*p + C (I/K) * (X * (C (j:ℂ) * p - X*derivative p))

private lemma obstacle_coeff (K j : ℝ) (u : ℂ) (p : ℂ[X]) (i : ℕ) :
    (obstacle K j u p).coeff (i+1) =
      (1-u)*p.coeff (i+1) + (I/K)*(j-i)*p.coeff i := by
  rw [obstacle,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_mul,coeff_sub,coeff_C_mul]
  cases i with
  | zero => simp; ring
  | succ _ => rw [coeff_X_mul,coeff_derivative]; push_cast; ring

variable {D d : ℕ} {j K ε : ℝ} {u : ℂ} {p : ℂ[X]}

private lemma recursion (k : 1 ≤ K) (dj : d ≤ j) (jk : j ≤ K) (un : ‖u‖ = 1) (dD : d ≤ D)
    (high : ∀ i, d < i → ‖p.coeff i‖ ≤ ε)
    (err : ∀ i, ‖(obstacle K j u p).coeff i‖ ≤ ε) :
    ∀ i, (j-d) * ‖p.coeff i‖ ≤ (2*K+1)^D * (3*K^2*ε) := by

  have kp : 0 < K := zero_lt_one.trans_le k
  have ep := (norm_nonneg _).trans (err 0)
  have g := sub_nonneg.mpr dj
  have l : j-d ≤ K := (sub_le_self _ (by positivity)).trans jk
  have r (i : ℕ) (t : i ≤ d) :
      (j-i) * ‖p.coeff i‖ ≤ K * (ε + 2 * ‖p.coeff (i+1)‖) := by
    have b : ‖(I/K)*(j-i)*p.coeff i‖ ≤ ε + 2 * ‖p.coeff (i+1)‖ := by
      rw [← add_sub_cancel_left ((1-u)*p.coeff (i+1)) ((I/K)*(j-i)*p.coeff i),
        ← obstacle_coeff]
      refine (norm_sub_le ..).trans (add_le_add (err _) ?_)
      rw [norm_mul]
      gcongr
      exact (norm_sub_le ..).trans (by rw [un,norm_one]; norm_num)
    have ji : (i:ℝ) ≤ j := (Nat.cast_le.mpr t).trans dj
    rw [norm_mul,norm_mul,norm_div, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg kp.le, show (j:ℂ) - i = ((j-i:ℝ):ℂ) by simp,
      Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr ji),
      one_div, mul_assoc, inv_mul_le_iff₀ kp] at b
    exact b
  have sq : K*ε ≤ K^2*ε := mul_le_mul_of_nonneg_right (by nlinarith) ep
  have small (i) (t : i ≤ d) :
      (j-d) * ‖p.coeff i‖ ≤ (2*K+1)^d * (3*K^2*ε) := by
    refine triangular (v := fun i => (j-d)* ‖p.coeff i‖) (by positivity) (by positivity)
      ?_ ?_ i t
    · linarith only [sq,r d le_rfl,mul_le_mul_of_nonneg_left (high (d+1) (by omega)) kp.le]
    · intro a lt
      have aj : 1 ≤ j-a := by
        have : (a:ℝ) + 1 ≤ d := by exact_mod_cast lt
        linarith
      linarith only [mul_le_mul_of_nonneg_right aj (mul_nonneg g (norm_nonneg (p.coeff a))),
        mul_le_mul_of_nonneg_left (r a lt.le) g, mul_le_mul_of_nonneg_right l
          (mul_nonneg kp.le ep), mul_nonneg (sq_nonneg K) ep]
  have base : 1 ≤ 2*K+1 := by linarith
  intro i
  rcases le_or_gt i d with t|t
  · exact (small _ t).trans (by gcongr)
  refine (mul_le_mul l (high i t) (norm_nonneg _) kp.le).trans
    (le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ base)))
  linarith [mul_nonneg kp.le ep]

private def loss (D : ℕ) (K : ℝ) : ℝ := Expansion.cost D 1 * (2*K+1)^D * (3*K^2)

private lemma detect (k : 1 ≤ K) (dj : d ≤ j) (jk : j ≤ K) (un : ‖u‖ = 1)
    (dD : d ≤ D) (dg : p.natDegree ≤ D)
    (high : ∀ i, d < i → ‖p.coeff i‖ ≤ ε)
    (err : ∀ i, ‖(obstacle K j u p).coeff i‖ ≤ ε) {z : ℂ} (zn : ‖z‖ ≤ 1) :
    (j-d)*‖p.eval z‖ ≤ loss D K * ε := by
  have c : ‖((j-d:ℝ):ℂ)‖ = j-d := by
    rw [Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr dj)]
  have r := Expansion.bound_eval (p := C ((j-d:ℝ):ℂ) * p) (D := D)
    (by compute_degree!) (fun i => by
      rw [coeff_C_mul, norm_mul,c]; exact recursion k dj jk un dD high err i) zn
  rw [eval_mul,eval_C,norm_mul,c] at r
  exact r.trans (le_of_eq (by unfold loss; ring))


/-- Pivot improvement at the center (pivot zero).
Only needs high coefficients small at one line of points. -/
public lemma center_improvement (D : ℕ) :
    ∃ c, 0 < c ∧ c < 1 ∧
    ∀ {C : TriCat.{0}} {P : ℂ → Price C} {F} {j : ℝ} {d : ℕ},
      d ≤ j → j ≤ D → Vertical P D → PolyOn P uhp F D → Pivot P 1 j →
      (∀ w : ℂ, w.im = 1/4 → ‖w‖ ≤ 1/2 → ∀ X i, d < i →
        ‖(F X).coeff i‖ ≤ c*(j-d)*(P w).mass X) →
      ∀ z : ℂ, 0 < z.im → ‖z‖ ≤ 1/16 → ∀ v ∈ velocities P z,
        (z^2*v).im ≤ (j-c*(j-d))*z.im := by
  let K := amplifier D
  have k : 1 ≤ K := amp_one (by positivity)
  have kp : 0 < K := zero_lt_one.trans_le k
  have dk : D ≤ K := by unfold K amplifier; linarith [(Nat.cast_nonneg (α := ℝ) D)]
  obtain ⟨B,b,rule⟩ := Touch.rule (D+2) (128*K) (by positivity)
  let L := loss D K
  have lp : 0 < L := by unfold L loss; have := Expansion.cost_pos D 1; positivity
  obtain ⟨c,cp,l⟩ := exists_between (show 0 < min 1 (min (1/(2*K)) (1/(2*L*(B+1)))) by positivity)
  rw [lt_min_iff,lt_min_iff,lt_div_iff₀' (by positivity),lt_div_iff₀' (by positivity)] at l

  refine ⟨c,cp,l.1,?_⟩
  intro C P F j d dj jd h f pv high z hz zn
  have d0 := Nat.cast_nonneg (α := ℝ) d
  let δ := c*(j-d)
  have g := sub_nonneg.mpr dj
  have jk := jd.trans dk
  have dD := Nat.cast_le.mp (dj.trans jd)
  have dp : 0 ≤ δ := mul_nonneg cp.le g
  have ds : δ ≤ 1/2 := by
    unfold δ; linarith only [l.2.1,mul_le_mul_of_nonneg_left ((sub_le_self j d0).trans jk) cp.le]
  refine barrier pv (fun w => h.germ) dp ?_ hz zn
  intro w y n v hv
  have n1 : ‖w‖ ≤ 1 := n.trans (by norm_num)
  have pos {t} (i : t ∈ closedBall w (1/16)) : 1/8 ≤ t.im := by
    have m := Complex.im_le_norm (w-t)
    rw [Complex.sub_im, norm_sub_rev, ← dist_eq_norm_sub] at m
    linarith [mem_closedBall.mp i]
  have bound : ∀ X, ‖tint P D j w X‖ ≤ (1-δ)*(P w).mass X := by
    refine rule n1 (fun t i => drive h pv (d0.trans dj) jd ?_ (pos i)) dp ds ?_
    · rw [mem_closedBall,dist_eq_norm_sub] at i; linarith [norm_sub_norm_le t w]
    intro e X u m pur un con
    have dg : (obstacle K j u (F X)).natDegree ≤ D+2 := by
      have := f.deg X
      unfold obstacle
      compute_degree!
      omega

    have coeff := con _ dg (fun t i => by
      have t0 : 0 < t.im := by linarith [pos i]
      simpa only [obstacle,eval_add,eval_mul,eval_sub,eval_C,eval_X,tint,K,
        f.eval_jet (upper_nhds t0), f.eval (show t ∈ uhp from t0)] using (by ring))
    have u := detect k dj jk un dD (f.deg X) (ε := (B+1)*δ*(P w).mass X)
      (fun i t => (high w y n X i t).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left dp (by linarith)) m.le))
      (fun i => (coeff i).trans (by gcongr; linarith)) n1
    rw [f.eval (by change 0 < w.im; linarith)] at u
    have gj : 0 < j-d := pos_of_mul_pos_right e cp.le
    unfold δ at u
    unfold L at l
    linarith only [u,mul_le_mul_of_nonneg_left pur g,
      mul_lt_mul_of_pos_right l.2.2 (mul_pos gj m)]
  have gw := h.germ (z := w) (by linarith)
  have v' := (Complex.re_le_norm _).trans ((tint_bound gw _).mp bound v hv)
  rw [div_mul_eq_mul_div,Complex.add_re,Complex.one_re,Complex.div_ofReal_re,
    sub_eq_add_neg 1,add_le_add_iff_left,div_le_iff₀ kp] at v'

  change _ ≤ _ - δ
  unfold K at *
  simp [sq] at v' ⊢
  linarith only [v',le_mul_of_one_le_right dp k]

end OAI.NumberTheory.Langlands.Price.Pivot
