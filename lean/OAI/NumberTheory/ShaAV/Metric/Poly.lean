module
public import OAI.NumberTheory.ShaAV.Disc.Eval

/-!
# Polynomial Lipschitz estimates

We use only the coefficient bounds, degree and number of terms.
-/

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.World

open MvPolynomial

variable (w : World) {ι : Type*}

lemma v_prod_le (s : Finset ι) {B : ℝ} {x : ι → ℂ}
    (hx : ∀ i ∈ s, w.v (x i) ≤ B) :
    w.v (∏ i ∈ s, x i) ≤ B ^ s.card := by
  rw [map_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => w.v.nonneg _) hx

private lemma loss_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ w.loss t := by mist only [ht]

private lemma loss_mono : Monotone w.loss := by
  intro a b h; cases w <;> simp [h]

private lemma add_step {R : ℝ} {u v : ℂ} {n : ℝ}
    (hu : w.v u ≤ R) (hv : w.v v ≤ w.loss n * R) :
    w.v (u+v) ≤ w.loss (n+1) * R := by
  cases w with
  | inf e =>
    rw [loss_inf, add_mul, one_mul, add_comm (_ * _)]
    exact ((inf e).v.add_le ..).trans (add_le_add hu hv)
  | fin => mist only [hu, hv]

lemma v_prod_sub_le (s : Finset ι) {B D : ℝ} (hD : 0 ≤ D) {x y : ι → ℂ}
    (hx : ∀ i ∈ s, w.v (x i) ≤ B) (hy : ∀ i ∈ s, w.v (y i) ≤ B)
    (hxy : ∀ i ∈ s, w.v (x i - y i) ≤ D) :
    w.v ((∏ i ∈ s, x i) - ∏ i ∈ s, y i) ≤ w.loss s.card * B ^ (s.card - 1) * D := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using mul_nonneg (loss_nonneg w (show (0:ℝ) ≤ 0 from le_rfl)) hD
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at hx hy hxy
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa [show w.loss 1 = 1 by mist only] using hxy.1
    rw [show ∀ a b c d : ℂ, a*b-c*d = (a-c)*b+c*(b-d) by intros; ring,
      mul_assoc]
    refine add_step w ?_ ?_
    · mist only [hxy.1, w.v_prod_le s hx.2]
    · have he : B ^ s.card = B * B ^ (s.card - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hs.card_pos]
      mist only [he, hy.1, ih hx.2 hy.2 hxy.2]

lemma v_monomial_sub_le (d : ι →₀ ℕ) {B D : ℝ} (hD : 0 ≤ D) {x y : ι → ℂ}
    (hx : ∀ i, w.v (x i) ≤ B) (hy : ∀ i, w.v (y i) ≤ B)
    (hxy : ∀ i, w.v (x i - y i) ≤ D) :
    w.v ((∏ i ∈ d.support, x i ^ d i) - ∏ i ∈ d.support, y i ^ d i) ≤
      w.loss d.degree * B ^ (d.degree - 1) * D := by
  simpa [Finset.prod_sigma, Finsupp.degree_apply] using
    w.v_prod_sub_le (d.support.sigma fun i => Finset.range (d i)) hD
      (x := fun p => x p.1) (y := fun p => y p.1)
      (fun _ _ => hx _) (fun _ _ => hy _) (fun _ _ => hxy _)

private lemma v_eval_sub_le_of_support (P : MvPolynomial ι ℂ) {B C D M : ℝ}
    (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hd : ∀ d ∈ P.support, w.loss d.degree * B ^ (d.degree - 1) ≤ M)
    (hc : ∀ d, w.v (P.coeff d) ≤ C) {x y : ι → ℂ}
    (hx : ∀ i, w.v (x i) ≤ B) (hy : ∀ i, w.v (y i) ≤ B)
    (hxy : ∀ i, w.v (x i - y i) ≤ D) :
    w.v (P.eval x - P.eval y) ≤ w.loss P.support.card * C * M * D := by
  have hC := (w.v.nonneg _).trans (hc 0)
  rw [eval_eq, eval_eq, ← Finset.sum_sub_distrib, mul_assoc, mul_assoc]
  refine w.v_sum _ _ (by positivity) fun d hd' => ?_
  rw [← mul_sub, map_mul]
  exact mul_le_mul (hc d) ((w.v_monomial_sub_le d hD hx hy hxy).trans
    (mul_le_mul_of_nonneg_right (hd d hd') hD)) (w.v.nonneg _) hC

lemma v_eval_sub_le (P : MvPolynomial ι ℂ) {B C D : ℝ} (hB : 1 ≤ B) (hD : 0 ≤ D)
    (hc : ∀ d, w.v (P.coeff d) ≤ C) {x y : ι → ℂ}
    (hx : ∀ i, w.v (x i) ≤ B) (hy : ∀ i, w.v (y i) ≤ B)
    (hxy : ∀ i, w.v (x i - y i) ≤ D) :
    w.v (P.eval x - P.eval y) ≤
      w.loss P.support.card * C * w.loss P.totalDegree * B ^ (P.totalDegree - 1) * D := by
  have h0 := loss_nonneg w (Nat.cast_nonneg (α := ℝ) P.totalDegree)
  rw [mul_assoc _ (w.loss P.totalDegree)]
  refine v_eval_sub_le_of_support w P hD (by positivity) ?_ hc hx hy hxy
  intro d hd
  have he : d.degree ≤ P.totalDegree := le_totalDegree hd
  exact mul_le_mul (loss_mono w (by exact_mod_cast he))
    (pow_le_pow_right₀ hB (Nat.sub_le_sub_right he _)) (by positivity) h0

lemma v_eval_sub_le_of_isHomogeneous {P : MvPolynomial ι ℂ} {n : ℕ}
    (hP : P.IsHomogeneous n) {B C D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hc : ∀ d, w.v (P.coeff d) ≤ C) {x y : ι → ℂ}
    (hx : ∀ i, w.v (x i) ≤ B) (hy : ∀ i, w.v (y i) ≤ B)
    (hxy : ∀ i, w.v (x i - y i) ≤ D) :
    w.v (P.eval x - P.eval y) ≤ w.loss P.support.card * C * w.loss n * B ^ (n - 1) * D := by
  have h0 := loss_nonneg w (Nat.cast_nonneg (α := ℝ) n)
  rw [mul_assoc _ (w.loss n)]
  refine v_eval_sub_le_of_support w P hD (by positivity) ?_ hc hx hy hxy
  intro d hd
  rw [Finsupp.degree_apply, ← hP.degree_eq_sum_deg_support hd]

end OAI.NumberTheory.RankCircuits.EC.World
