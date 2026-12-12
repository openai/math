module

public import OAI.NumberTheory.Transcendence.Schanuel.Window.DFT
public import OAI.NumberTheory.Transcendence.Shared.TaylorShift

/-!
# Localized analytic rows

Over-sampling a polynomial on the circle, we output jets at a moving point
in the disk. This is a disk version of jet evaluation in MH §C.3. The
buffer (sample count minus coefficient count) allows exponential
localization at the boundary: we can multiply by a peak polynomial of
degree up to the buffer. The resulting explicit kernel is a DFT followed
by a jet matrix, modulo the unused rows. This leaves exactly an innovation
subquotient at the *center* of the disk (see Schanuel §K.4).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Window

open Matrix Metric Filter
open scoped Topology

/-- Taylor translation, modes to jet outputs. -/
def jetMatrix (n m : ℕ) (z : ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun i j => (j.val.choose i.val : ℂ) * z ^ (j.val - i.val)

variable {n m : ℕ}

lemma jetMatrix_zero (i : Fin m) (j : Fin n) :
    jetMatrix n m 0 i j = if i.val = j.val then 1 else 0 := by
  rcases lt_trichotomy i.val j.val with h|h|h
  · simp [jetMatrix, h.ne, zero_pow (Nat.sub_pos_of_lt h).ne']
  · simp [jetMatrix, h]
  · simp [jetMatrix, h.ne', Nat.choose_eq_zero_of_lt h]

lemma analyticAt_jetMatrix (i : Fin m) (j : Fin n) (z : ℂ) :
    AnalyticAt ℂ (fun w => jetMatrix n m w i j) z :=
  analyticAt_const.mul (analyticAt_id.pow _)

private lemma tcoeff_pow (z : ℂ) (j i : ℕ) :
    tcoeff (fun w => w ^ j) z i = (j.choose i : ℂ) * z ^ (j - i) := by
  rw [tcoeff, iteratedDeriv_pow, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, smul_eq_mul, mul_assoc]
  exact inv_mul_cancel_left₀ (by exact_mod_cast i.factorial_ne_zero) _

lemma jetMatrix_inv (h : m ≤ n) (z : ℂ) :
    jetMatrix n m z * jetMatrix m n (-z) = 1 := by
  ext i j
  have hs := hasSum_tcoeff_shift (f := fun w => w ^ j.val) (by fun_prop)
    (show (0 : ℂ) ∈ ball (-z) (‖z‖+1) by simp) i.val
  simp_rw [tcoeff_pow, smul_eq_mul, sub_neg_eq_add, zero_add] at hs
  have e := hs.tsum_eq
  rw [tsum_eq_sum (s := Finset.range n), ← Fin.sum_univ_eq_sum_range] at e
  · rw [mul_apply, one_apply]
    refine Eq.trans (b := jetMatrix m m 0 i j) e ?_
    simp only [jetMatrix_zero, Fin.ext_iff]
  · intro k hk
    have : j.val < k := by simp at hk; omega
    rw [Nat.choose_eq_zero_of_lt this, Nat.cast_zero, zero_mul, mul_zero]

lemma jetMatrix_bound {N r : ℕ} (i : Fin m) (j : Fin n) (hi : i.val < r ∨ n ≤ r)
    (hj : j.val < N) {ρ : ℝ} (hr : 0 < ρ) (hu : ρ ≤ 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖jetMatrix n m z i j‖ ≤ (1 + ρ) ^ N / ρ ^ r := by
  rcases lt_or_ge j.val i.val with h|h
  · rw [jetMatrix, of_apply, Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul, norm_zero]
    positivity
  · rw [jetMatrix, of_apply, ← tcoeff_pow]
    refine (norm_tcoeff_le hr (DifferentiableOn.diffContOnCl (by fun_prop)) (C := (1+ρ)^N)
      ?_ _).trans ?_
    · intro w hw
      rw [norm_pow]
      have : ‖w‖ ≤ 1 + ρ := by
        calc
          _ ≤ ‖z‖ + dist w z := by rw [dist_comm]; simpa using dist_triangle (0:ℂ) z w
          _ ≤ _ := add_le_add hz (mem_sphere.mp hw).le
      exact (pow_le_pow_left₀ (norm_nonneg _) this _).trans
        (pow_le_pow_right₀ (by linarith only [hr]) hj.le)
    · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_of_le_one hr.le hu (by omega))

def sweep (w : ℂ) (j : Fin n) : ℂ :=
  ∑ l : Fin n, w ^ l.val * dft n l j

private lemma sweep_mode (w : ℂ) (i : Fin n) :
    ∑ j, sweep w j * (dft n)ᴴ j i = w ^ i.val := by
  unfold sweep
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, ← Matrix.mul_apply,
    dft_mul_conjTranspose, one_apply]
  simp

private lemma sweep_peak (z w : ℂ) (k : ℕ) (i : Fin n) (hi : i.val + k < n) :
    ∑ j, sweep w j * (dft n)ᴴ j i * (z + sample j) ^ k =
      w ^ i.val * (z + w) ^ k := by
  induction k generalizing i with
  | zero => simpa using sweep_mode w i
  | succ k ih =>
    let i' : Fin n := ⟨i.val + 1, by omega⟩
    calc
      _ = ∑ j, (sweep w j * (dft n)ᴴ j i * (z + sample j) ^ k * z +
          sweep w j * (dft n)ᴴ j i' * (z + sample j) ^ k) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [dft_conjTranspose_apply, dft_conjTranspose_apply, show i'.val = i.val + 1 from rfl]
            ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ih i (by omega),
            ih i' (by dsimp [i']; omega), show i'.val = i.val + 1 from rfl]
        ring

def jetFamily (k : ℕ) (z : Circle) (j : Fin n) (w : ℂ) : ℂ :=
  sweep w j * ((z + sample j : ℂ) / (z + w)) ^ k / (sample j : ℂ) ^ k

private lemma plus_lower (z : Circle) {ρ : ℝ} {w : ℂ} (hw : dist w (z : ℂ) ≤ ρ) :
    2 - ρ ≤ ‖z + w‖ := by
  have h := norm_add_le ((z : ℂ) + w) (z - w)
  rw [show (z : ℂ) + w + (z - w) = 2 * z by ring, norm_mul,
      Circle.norm_coe, mul_one, Complex.norm_ofNat, ← dist_eq_norm, dist_comm] at h
  linarith

private lemma plus_ne (z : Circle) {w : ℂ} (hw : w ∈ closedBall (z : ℂ) 1) :
    (z : ℂ) + w ≠ 0 :=
  norm_pos_iff.mp ((by norm_num : (0:ℝ) < 2 - 1).trans_le (plus_lower z hw))

private lemma analyticAt_jetFamily (k : ℕ) (z : Circle) (j : Fin n) {w : ℂ}
    (hw : w ∈ closedBall (z : ℂ) 1) :
    AnalyticAt ℂ (jetFamily k z j) w := by
  unfold jetFamily sweep
  have hz := plus_ne z hw
  have hj := Circle.coe_ne_zero (sample j)
  fun_prop (disch := simp [hz, hj])

private lemma sum_jetFamily (k : ℕ) (z : Circle) (a b : Fin n) (hb : b.val = a.val + k)
    {w : ℂ} (hw : w ∈ closedBall (z : ℂ) 1) :
    ∑ j, jetFamily k z j w * (dft n)ᴴ j b = w ^ a.val := by
  have hz := plus_ne z hw
  apply mul_right_cancel₀ (pow_ne_zero k hz)
  rw [Finset.sum_mul, ← sweep_peak _ _ _ _ (by rw [← hb]; exact b.2)]
  apply Finset.sum_congr rfl
  intro j _
  rw [jetFamily, dft_conjTranspose_apply, dft_conjTranspose_apply, hb, pow_add, div_pow]
  have hj := Circle.coe_ne_zero (sample j)
  field_simp

/-- Rows in sample coordinates for localized Taylor evaluation after
conditioning on the zeroth through `k-1`st mode to be zero. -/
def spray (n m k : ℕ) (z : Circle) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun i j => tcoeff (jetFamily k z j) z i.val

lemma spray_on_tail {p k : ℕ} (z : Circle) (i : Fin m) (a : Fin p) (b : Fin n)
    (hb : b.val = a.val + k) :
    (spray n m k z * (dft n)ᴴ) i b = jetMatrix p m z i a := by
  have h : (fun w => ∑ j, jetFamily k z j w * (dft n)ᴴ j b) =ᶠ[𝓝 (z : ℂ)] (fun w => w ^ a.val) :=
    (eventually_mem_set.mpr (closedBall_mem_nhds _ one_pos)).mono fun w hw => sum_jetFamily k z ⟨a.val, by omega⟩ b hb hw
  rw [jetMatrix, of_apply, ← tcoeff_pow, ← tcoeff_congr h, mul_apply]
  simp_rw [spray, of_apply, tcoeff, smul_eq_mul]
  rw [iteratedDeriv_fun_sum]
  · simp_rw [iteratedDeriv_mul_const_field, Finset.mul_sum, ← mul_assoc]
  · intro j _
    have hz := analyticAt_jetFamily k z j (mem_closedBall_self zero_le_one)
    exact (hz.mul analyticAt_const).contDiffAt

open Real (exp log)

private lemma peak_est {ρ : ℝ} (hr : 0 < ρ) (hu : ρ ≤ 1) (z ξ : Circle)
    {w : ℂ} (hw : w ∈ sphere (z : ℂ) ρ) :
    ‖((z : ℂ) + ξ) / ((z : ℂ) + w)‖ ≤ exp (ρ - dist ξ z ^ 2 / 8) := by
  have hd := plus_lower z (mem_sphere.mp hw).le
  rw [norm_div, div_le_iff₀ (by linarith)]
  have h₁ : ‖(z : ℂ) + ξ‖ ≤ 2 * exp (-(dist ξ z ^ 2 / 8)) := by
    have e := parallelogram_law_with_norm ℂ (z : ℂ) (ξ : ℂ)
    rw [Circle.norm_coe, Circle.norm_coe, ← dist_eq_norm, dist_comm] at e
    change _ + dist ξ z ^ 2 = _ at e
    linarith [sq_nonneg (‖(z : ℂ) + ξ‖ - 2), Real.add_one_le_exp (-(dist ξ z ^ 2 / 8))]
  have h₂ : 2 ≤ exp ρ * ‖(z : ℂ) + w‖ := by
    calc
      _ ≤ (ρ + 1) * (2 - ρ) := by nlinarith only [hr,hu]
      _ ≤ _ := mul_le_mul (Real.add_one_le_exp _) hd (by linarith only [hu]) (by positivity)
  rw [sub_eq_add_neg, Real.exp_add, mul_right_comm]
  exact h₁.trans (mul_le_mul_of_nonneg_right h₂ (by positivity))

lemma spray_bound {k : ℕ} (hk : k ≤ n) {ρ : ℝ} (hr : 0 < ρ) (hu : ρ ≤ 1)
    (z : Circle) (i : Fin m) (j : Fin n) :
    ‖spray n m k z i j‖ ≤ n *
      exp (2 * (n:ℝ) * ρ - m * log ρ - k * (dist (sample j) z ^ 2 / 8)) := by
  rw [spray, of_apply]
  refine (norm_tcoeff_le hr
    (DifferentiableOn.diffContOnCl (fun w hw => (analyticAt_jetFamily k z j
      (closedBall_subset_closedBall hu (closure_ball_subset_closedBall hw))).differentiableWithinAt))
    (C := n * exp ρ ^ n * exp (ρ - dist (sample j) z ^ 2 / 8) ^ k) ?_ _).trans ?_
  · intro w hw
    have hw' : ‖w‖ ≤ exp ρ := by
      calc
        _ ≤ dist w (z : ℂ) + ‖(z : ℂ)‖ := by simpa using dist_triangle w (z : ℂ) 0
        _ ≤ _ := by rw [mem_sphere.mp hw, Circle.norm_coe]; exact Real.add_one_le_exp _
    rw [jetFamily, norm_div, norm_mul, norm_pow, norm_pow, Circle.norm_coe, one_pow, div_one]
    refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _) (peak_est hr hu z (sample j) hw) _)
      (by positivity) (by positivity)
    calc
      _ ≤ ∑ l : Fin n, ‖w ^ l.val * dft n l j‖ := norm_sum_le ..
      _ ≤ ∑ _l : Fin n, exp ρ ^ n * 1 := by
        apply Finset.sum_le_sum
        intro l _
        rw [norm_mul, norm_pow]
        exact mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) hw' _).trans
           (pow_le_pow_right₀ (Real.one_le_exp hr.le) l.isLt.le))
           (norm_dft_apply_le l j) (by positivity) (by positivity)
      _ = _ := by simp
  · rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,
      show ρ ^ i.val = exp ((i.val:ℝ) * log ρ) from by rw [Real.exp_nat_mul, Real.exp_log hr],
      mul_div_assoc, ← Real.exp_sub]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
    linarith only [mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ n by exact_mod_cast hk) hr.le,
      mul_le_mul_of_nonpos_right (show (i.val:ℝ) ≤ m by exact_mod_cast i.isLt.le) (Real.log_nonpos hr.le hu)]

/-- Numerical margins: jets cost ε; outside a δ-ball a spray column is
cheaper still by `2*R`. Here `t` is the small scaling parameter (λ). -/
structure Calibrated (t R ε δ : ℝ) (n m k : ℕ) : Prop where
  nozzleCost (a b : ℕ) (ha : a ≤ n) (hab : a ≤ m ∨ b ≤ m)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (i j) :
    ‖jetMatrix a b z i j‖ ≤ exp (ε / t)
  sprayCost (z : Circle) (i j) :
    ‖spray n m k z i j‖ ≤ exp (ε / t)
  sprayFar (z : Circle) (i j) (h : δ ≤ dist (sample j) z) :
    ‖spray n m k z i j‖ ≤ exp ((ε - 2*R) / t)

private lemma calibrate {t R ε δ ρ : ℝ} {k : ℕ} (hm : 0 < m) (hk : k ≤ n)
    (ht : 0 < t) (hδ : 0 < δ) (hr : 0 < ρ) (hu : ρ ≤ 1)
    (hbase : t * (3 * n * ρ - 2 * m * log ρ) ≤ ε)
    (hfar : 2*R ≤ t * k * (δ^2/8)) :
    Calibrated t R ε δ n m k := by
  have hcost := (le_div_iff₀' ht).mpr hbase
  have hpm : log ρ ≤ 0 := Real.log_nonpos hr.le hu
  have hpm' := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) m) hpm
  have sn : (n:ℝ) ≤ exp (n * ρ - m * log ρ) := by
    calc
      _ ≤ exp (n * ρ - log ρ) := by
        rw [Real.exp_sub, Real.exp_log hr, le_div_iff₀ hr]
        linarith only [Real.add_one_le_exp (n * ρ)]
      _ ≤ _ := Real.exp_le_exp.mpr (by
        linarith only [mul_le_mul_of_nonpos_right (show (1:ℝ) ≤ m by exact_mod_cast hm) hpm])
  have c (z : Circle) (i j) :
      ‖spray n m k z i j‖ ≤ exp (ε/t - k*(dist (sample j) z ^ 2 / 8)) := by
    refine (spray_bound hk hr hu z i j).trans <|
      (mul_le_mul_of_nonneg_right sn (by positivity)).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hcost]
  constructor
  · intro a b ha hab z hz i j
    refine (jetMatrix_bound i j (r := m) (by omega) (j.isLt.trans_le ha) hr hu hz).trans ?_
    refine (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (show 1 + ρ ≤ exp ρ by
        linarith only [Real.add_one_le_exp ρ]) n) (by positivity)).trans ?_
    rw [show ρ ^ m = exp ((m:ℝ)*log ρ) by rw [Real.exp_nat_mul, Real.exp_log hr],
      ← Real.exp_nat_mul, ← Real.exp_sub]
    exact Real.exp_le_exp.mpr (by linarith only [hcost, hpm', show 0 ≤ n * ρ by positivity])
  · exact fun z i j => (c z i j).trans (Real.exp_le_exp.mpr (sub_le_self _ (by positivity)))
  · intro z i j h
    rw [sub_div]
    refine (c z i j).trans (Real.exp_le_exp.mpr (sub_le_sub_left ?_ _))
    rw [div_le_iff₀' ht, ← mul_assoc]
    exact hfar.trans (by gcongr)

/-- Choose number of windows `P` and buffer index `p`, and as a function
of the temperature parameter, a window width. The buffer is long enough
for spatial localization, but costs little in the averaging argument. -/
lemma calibration {a : ℕ} (ha : 0 < a) {R ε δ : ℝ}
    (hR : 0 ≤ R) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (P : ℕ) (p : Fin P) (M : ℝ → ℕ) (s : ℝ), a ∣ P ∧
      (p.val:ℝ) * (2*R) ≤ P * ε ∧
      (∀ t, 0 < t → 0 < M t) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), t * M t ≤ s ∧
        Calibrated t R ε δ (P * M t) (M t) (p.val * M t) := by
  obtain ⟨L, hdvd, hL, hLL⟩ : ∃ L : ℕ, a ∣ L ∧ 1 < L ∧ 2*R ≤ L * ε := by
    obtain ⟨L, h⟩ := exists_nat_gt (max 1 (2*R/ε))
    have h' := h.trans_le (show (L:ℝ) ≤ (↑(a*L) : ℝ) by
      exact_mod_cast Nat.le_mul_of_pos_left L ha)
    exact ⟨a*L, dvd_mul_right _ _,
      by exact_mod_cast (le_max_left _ _).trans_lt h',
      (div_le_iff₀ hε).mp ((le_max_right _ _).trans h'.le)⟩
  obtain ⟨B,hB,hB'⟩ : ∃ B : ℝ, 0 < B ∧ 2*R ≤ B*(δ^2/8) := by
    refine ⟨2*R/(δ^2/8) + 1, by positivity, ?_⟩
    rw [← div_le_iff₀ (by positivity)]
    exact le_add_of_nonneg_right zero_le_one
  have hl : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  obtain ⟨ρ,hr,hu,hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ 2*B*(3*L)*ρ ≤ ε/2 :=
    ⟨min 1 (ε/2 / (2*B*(3*L))), by positivity, min_le_left _ _,
      (le_div_iff₀' (by positivity)).mp (min_le_right _ _)⟩
  obtain ⟨p,hp,hp'⟩ : ∃ p : ℕ, 0 < p ∧ 2*B*(2*(-log ρ)) ≤ p * (ε/2) := by
    obtain ⟨p,hp⟩ := exists_nat_gt (max 0 (2*B*(2*(-log ρ)) / (ε/2)))
    exact ⟨p, by exact_mod_cast (le_max_left _ _).trans_lt hp,
      (div_le_iff₀ (by positivity)).mp ((le_max_right _ _).trans hp.le)⟩
  have hpL : p < L*p := by simpa using (Nat.mul_lt_mul_right hp).mpr hL
  let w := B / p
  have hw : 0 < w := by unfold w; positivity
  have e : (p:ℝ) * w = B := mul_div_cancel₀ _ (by positivity)
  let M (t : ℝ) := ⌈w/t⌉₊
  have hM t (ht : 0 < t) : 0 < M t := by unfold M; positivity
  refine ⟨L*p, ⟨p,hpL⟩, M, 2*w, hdvd.trans (dvd_mul_right ..), ?_, hM, ?_⟩
  · dsimp only
    rw [Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_left hLL (Nat.cast_nonneg (α := ℝ) p)]
  filter_upwards [Ioc_mem_nhdsGT hw] with t ht
  have ht0 := ht.1
  have ht₁ : w ≤ t * M t := (div_le_iff₀' ht0).mp (Nat.le_ceil _)
  have ht₂ : t * M t ≤ 2*w := by
    calc
      _ ≤ t * (w/t + 1) := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (by positivity)).le ht0.le
      _ ≤ 2*w := by rw [mul_add, mul_div_cancel₀ _ ht0.ne']; linarith only [ht.2]
  have hp₁ := mul_le_mul_of_nonneg_left ht₁ (Nat.cast_nonneg (α := ℝ) p)
  rw [e] at hp₁
  refine ⟨ht₂, calibrate (hM t ht0) (Nat.mul_le_mul_right _ hpL.le) ht0 hδ hr hu ?_ ?_⟩
  · have e' : (p:ℝ) * (t * M t) ≤ 2*B := by
      calc
        _ ≤ p * (2*w) := mul_le_mul_of_nonneg_left ht₂ (by positivity)
        _ = _ := by rw [mul_left_comm, e]
    have h₁ := mul_le_mul_of_nonneg_right e' (show 0 ≤ 3*L*ρ by positivity)
    have h₂ : t * M t * (2 * (-log ρ)) ≤ ε/2 := by
      apply le_of_mul_le_mul_left _ (show 0 < (p:ℝ) by positivity)
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right e'
        (mul_nonneg (by positivity) (neg_nonneg.mpr (Real.log_nonpos hr.le hu)))).trans hp'
    rw [Nat.cast_mul, Nat.cast_mul]
    linarith only [h₁, hρ, h₂]
  · rw [Nat.cast_mul, mul_left_comm t]
    exact hB'.trans (mul_le_mul_of_nonneg_right hp₁ (by positivity))

end OAI.NumberTheory.Transcendence.Schanuel.Window
