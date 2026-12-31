module

public import OAI.NumberTheory.Langlands.Price.BrodyAPI
import OAI.NumberTheory.Langlands.Price.Touch
import OAI.NumberTheory.Langlands.Price.AffineJet
import OAI.NumberTheory.Langlands.Price.TriBound
import OAI.NumberTheory.Langlands.Price.CompareBasic

/-!
# Brody rescaling bound

At scale where pace ≤ 1 we improve it uniformly at center:
contact would give a polynomial approximating an exponential too
well. Then maximize pace times distance-to-boundary.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Price

open Metric Set Polynomial

variable {D : ℕ}

private lemma triangular_poly {p : ℂ[X]} {u : ℂ} {M : ℝ}
    (d : p.natDegree ≤ D) (un : ‖u‖ = 1) (m : 0 ≤ M)
    (c : ∀ k, ‖(derivative p - C u * p).coeff k‖ ≤ M) :
    ‖p.eval 0‖ ≤ (D+1+1 : ℝ)^(D+1) * M := by
  rw [← coeff_zero_eq_eval_zero]
  refine triangular (v := fun i => ‖p.coeff i‖) (by positivity) m ?_ ?_ 0 (Nat.zero_le _)
  · rwa [coeff_eq_zero_of_natDegree_lt (by omega),norm_zero]
  intro i l
  have v := c i
  rw [coeff_sub,coeff_C_mul,norm_sub_rev] at v
  have s := norm_sub_norm_le (u * p.coeff i) ((derivative p).coeff i)
  have j : (i:ℝ) + 1 ≤ D+1 := by exact_mod_cast l
  rw [norm_mul,un,one_mul] at s
  have b := sub_le_iff_le_add.mp (s.trans v)
  refine b.trans (add_le_add le_rfl ?_)
  rw [coeff_derivative, norm_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((norm_add_le ..).trans (by simpa using j)) (norm_nonneg _)


private def Gain (D : ℕ) (δ : ℝ) : Prop :=
  ∀ {C : TriCat.{0}} {P : ℂ → Price C}, IsPolyOn P (ball 0 1) D →
    (∀ z ∈ ball (0:ℂ) 1, ∀ X, ‖jet P z X‖ ≤ (P z).mass X) →
    ∀ X, ‖jet P 0 X‖ ≤ (1-δ) * (P 0).mass X

private lemma gain (D : ℕ) : ∃ δ, 0 < δ ∧ δ < 1 ∧ Gain D δ := by
  obtain ⟨B,b,h⟩ := Touch.rule D 1 zero_lt_one
  let R := (D+1+1 : ℝ)^(D+1)
  obtain ⟨δ,e,l⟩ := exists_between (show 0 < min (1/2) (1/(2*R*B)) by unfold R; positivity)
  rw [lt_min_iff,lt_div_iff₀' (show 0 < 2*R*B by unfold R; positivity)] at l
  refine ⟨δ,e,by linarith [l.1],?_⟩
  rintro C P ⟨F,f⟩ unit
  have m : closedBall (0:ℂ) (1/16) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  refine h (by simp) ?_ e.le l.1.le ?_
  · intro w i
    have g := f.toGerm (isOpen_ball.mem_nhds (m i))
    exact ⟨g,g.bddJet.charge,unit _ (m i),0,1,by simp⟩
  intro _ X u pos pure un q
  have d := f.deg X
  have low := triangular_poly d un (M := B*δ*(P 0).mass X) (by positivity)
    (q _ (by compute_degree!) (fun w i => by
      rw [eval_sub,eval_mul,eval_C,f.eval_jet (isOpen_ball.mem_nhds (m i)),f.eval (m i)]))

  rw [f.eval (mem_ball_self zero_lt_one)] at low
  unfold R at l
  linarith only [low,pure,mul_lt_mul_of_pos_right l.2 pos]

variable {C : TriCat.{0}} {P : ℂ → Price C} {z w : ℂ} {r δ : ℝ} {s : Set ℂ}

private lemma pace_bound (e : 0 < δ) (l : δ < 1) (gain : Gain D δ)
    (rp : 0 < r) (p : IsPolyOn P s D) (m : ball z r ⊆ s) :
    pace P z ≤ (4/δ)/r := by
  have g {w} (i : w ∈ closedBall z (r/2)) : Germ P w :=
    p.toGerm (Filter.mem_of_superset (isOpen_ball.mem_nhds
      (closedBall_subset_ball (by linarith) i)) m)
  have mz := mem_closedBall_self (x := z) (half_pos rp).le
  obtain ⟨w,i,best⟩ := (isCompact_closedBall z (r/2)).exists_isMaxOn ⟨_,mz⟩
    ((show ContinuousOn (fun x => r/2 - dist x z) _ by fun_prop).mul
      (fun x j => (g j).paceContinuous.continuousWithinAt))

  let a := r/2 - dist w z
  let M := a * pace P w
  suffices δ*M ≤ 2 by
    have : r/2 * pace P z ≤ M := by simpa using best mz
    rw [le_div_iff₀ rp, le_div_iff₀ e]
    linarith only [mul_le_mul_of_nonneg_left this e.le, ‹δ*M ≤ 2›]
  have ap : 0 ≤ a := sub_nonneg.mpr i
  rcases le_or_gt M 0 with n|mp
  · exact (mul_nonpos_of_nonneg_of_nonpos e.le n).trans (by norm_num)
  have ap' : 0 < a := lt_of_le_of_ne ap (by
    intro v; unfold M at mp; rw [← v, zero_mul] at mp; exact lt_irrefl _ mp)
  let ρ := a / (M+1)
  have hp : 0 < ρ := by unfold ρ; positivity
  have rel : ρ * (M+1) = a := div_mul_cancel₀ _ (by positivity)
  have loc x (j : x ∈ ball (0:ℂ) 1) :
      (w + ρ*x ∈ closedBall z (r/2)) ∧ ρ * pace P (w+ρ*x) ≤ 1 := by
    let y : ℂ := w+ρ*x
    have d : ρ*M ≤ r/2 - dist y z := by
      have dy : dist y w ≤ ρ := by
        simp only [y,dist_eq_norm_sub,add_sub_cancel_left,norm_mul,Complex.norm_real,
          Real.norm_of_nonneg hp.le]
        exact mul_le_of_le_one_right hp.le (by simpa using (mem_ball.mp j).le)
      unfold a at rel
      linarith only [dy,rel,dist_triangle y w z]
    have k : y ∈ closedBall z (r/2) := sub_nonneg.mp (le_trans (by positivity) d)

    refine ⟨k, le_of_mul_le_mul_left ?_ mp⟩
    rw [mul_one, ← mul_assoc, mul_comm M ρ]
    exact (mul_le_mul_of_nonneg_right d (g k).bddJet.expense.best_nonneg).trans (best k)
  obtain ⟨F,f⟩ := p
  have unit x (j : x ∈ ball (0:ℂ) 1) X :
      ‖jet (fun x => P (w+ρ*x)) x X‖ ≤ (P (w+ρ*x)).mass X := by
    obtain ⟨k,L⟩ := loc x j
    rw [(g k).affine_jet,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le]
    refine (mul_le_mul_of_nonneg_left ((g k).bddJet.expense.le X) hp.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left ((P _).mass_nonneg X) L
  have pw : pace P w ≤ (1-δ)/ρ := by
    refine (g i).bddJet.expense.best_le (div_nonneg (by linarith) hp.le) fun X => ?_
    rw [div_mul_eq_mul_div, le_div_iff₀' hp]
    have h := gain ((f.affine (a := w) (b := ρ)
      (fun x j => m (closedBall_subset_ball (by linarith) (loc x j).1))).isPolyOn) unit X
    rw [(g (loc 0 (mem_ball_self zero_lt_one)).1).affine_jet,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg hp.le,mul_zero,add_zero] at h
    exact h
  rw [le_div_iff₀' hp] at pw
  have em : M ≤ (M+1)*(1-δ) := by
    calc
      _ = (M+1) * (ρ * pace P w) := by rw [← mul_assoc,mul_comm _ ρ,rel]
      _ ≤ _ := by gcongr
  linarith only [em,e]

private lemma line (e : 0 < δ) (l : δ < 1) (g : Gain D δ)
    (rp : 0 < r) (p : IsPolyOn P s D)
    (m : ∀ x ∈ segment ℝ z w, ball x (r/2) ⊆ s) {B : ℝ} (b : 8/δ ≤ B) :
    (P z).Close (P w) (B * ‖w-z‖ / r) := by
  have f x i := p.toGerm (Filter.mem_of_superset (ball_mem_nhds x (half_pos rp)) (m x i))
  refine (close_line f (by positivity : 0 ≤ (4/δ)/(r/2)) ?_).mono ?_
  · intro x i
    exact (f x i).disk'.mp ((f x i).bddJet.expense.at_best
      (pace_bound e l g (half_pos rp) p (m x i)))
  · calc
      _ = 8/δ * ‖w-z‖ / r := by ring
      _ ≤ _ := by gcongr

private lemma disk_line (e : 0 < δ) (l : δ < 1) (g : Gain D δ)
    (rp : 0 < r) (p : IsPolyOn P (ball z r) D)
    (hw : ‖w-z‖ ≤ r/2) {B : ℝ} (b : 8/δ ≤ B) :
    (P z).Close (P w) (B * ‖w-z‖ / r) := by
  refine line e l g rp p ?_ b
  intro x i y j
  have hx : x ∈ closedBall z (r/2) :=
    (convex_closedBall ..).segment_subset (mem_closedBall_self (by positivity))
      (by rwa [mem_closedBall,dist_eq_norm_sub]) i
  exact mem_ball.mpr (by linarith [dist_triangle y x z, mem_closedBall.mp hx,mem_ball.mp j])


private lemma bounds (D : ℕ) : ∃ B, BrodyBound D B := by
  obtain ⟨δ,e,l,g⟩ := gain D
  let K := 8/δ
  let R := Expansion.cost D (2 / (1/2)) * Real.exp K
  have k : 1 ≤ K := (le_div_iff₀ e).mpr (by linarith)
  refine ⟨max K R, k.trans (le_max_left ..), ?_,
    fun rp p _ hw => disk_line e l g rp p hw (le_max_left ..), ?_⟩
  · intro C P F p X i
    refine (Expansion.disk_coeff (p.deg X) (r := 1/2) (by norm_num) (z := 0)
      (by simp) (M := Real.exp K * (P 0).mass X) ?_ i).trans ?_
    · intro w hw
      rw [mem_closedBall,dist_eq_norm_sub] at hw
      have v := disk_line e l g zero_lt_one p.isPolyOn hw (B := K) le_rfl
      rw [div_one] at v
      rw [p.eval (by rw [mem_ball,dist_eq_norm_sub]; linarith)]
      exact ((P w).norm_Z_le_mass X).trans ((v.mono (mul_le_of_le_one_right (by linarith)
        (by linarith))).mass X)
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right ..) ((P 0).mass_nonneg X)
  · intro C P p z w hz hw
    refine line e l g (lt_min hz hw) p ?_ (le_max_left ..)
    intro x i y j
    have v : min z.im w.im ≤ x.im :=
      (convex_halfSpace_ge Complex.imCLM.isLinear _).segment_subset
        (min_le_left z.im w.im) (min_le_right z.im w.im) i
    rw [mem_ball,dist_comm,dist_eq_norm_sub] at j
    have h := Complex.im_le_norm (x-y)
    rw [Complex.sub_im] at h
    change 0 < y.im
    linarith [lt_min hz hw]

public theorem brody_closed : Brody := by
  constructor
  intro D
  rw [brody,dite_eq_left (bounds D)]
  exact (bounds D).choose_spec

end OAI.NumberTheory.Langlands.Price
