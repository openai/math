module

public import OAI.Tactic.Langlands.Rapid.Grade

/-! # Proof rules for `eventual_growth` -/

@[expose] public section

noncomputable section

namespace OAI.Tactic.Langlands.Rapid

open Real Filter Topology

variable (α : Type) (c : Ctx α) (p q : α → ℝ) (g h i : Grade)

def Band (u : Bool) : Prop :=
  ∃ D, ∀ᶠ k in c.l, 0 ≤ p k ∧ p k ≤ exp (g (c.x k) + D) ∧
    (u = true → exp (g (c.x k) - D) ≤ p k)

variable (u v : Bool)

lemma bandExp (hp : Linear α c p g) :
    Band α c (fun k => exp (p k)) g true := by
  obtain ⟨D, hd⟩ := hp
  use D
  filter_upwards [hd] with k hk
  obtain ⟨a, b⟩ := abs_le.mp hk
  exact ⟨(exp_pos _).le, exp_le_exp.mpr (by linarith), fun _ => exp_le_exp.mpr (by linarith)⟩

lemma bandConst (d : ℝ) (hd : 0 < d) : Band α c (fun _ => d) nil true := by
  simpa only [exp_log hd] using bandExp α c _ _ (linConst _ _ (log d))

lemma bandWeak (d : ℝ) (hd : 0 ≤ d) : Band α c (fun _ => d) nil false := by
  use d
  exact Eventually.of_forall fun _ =>
    ⟨hd, by simp [nil]; linarith [add_one_le_exp d], by simp⟩

lemma bandX : Band α c c.x (cons log 1 nil) true := by
  use 0
  filter_upwards [c.tends.eventually (eventually_gt_atTop 0)] with k hk
  simp [cons, nil, exp_log hk, hk.le]

lemma bandLog : Band α c (fun k => log (c.x k)) (cons ll 1 nil) true := by
  use 0
  filter_upwards [c.tends.eventually (eventually_gt_atTop 1)] with k hk
  simp [cons, nil, ll, exp_log (log_pos hk), (log_pos hk).le]

lemma bandMul (hp : Band α c p g u) (hq : Band α c q h v) (e : AddG g h i) :
    Band α c (fun k => p k * q k) i (u && v) := by
  obtain ⟨C, hc⟩ := hp
  obtain ⟨D, hd⟩ := hq
  use C+D
  filter_upwards [hc, hd] with k ⟨p0, p1, p2⟩ ⟨q0, q1, q2⟩
  refine ⟨mul_nonneg p0 q0, ?_, ?_⟩
  · rw [← e, add_add_add_comm, exp_add]
    exact mul_le_mul p1 q1 q0 (exp_pos _).le
  · rw [← e, add_sub_add_comm, exp_add, Bool.and_eq_true]
    rintro ⟨r, s⟩
    exact mul_le_mul (p2 r) (q2 s) (exp_pos _).le p0

lemma bandInv (hp : Band α c p g true) (e : Scale (-1) g h) :
    Band α c (fun k => (p k)⁻¹) h true := by
  obtain ⟨C, hc⟩ := hp
  use C
  filter_upwards [hc] with k ⟨p0, p1, p2⟩
  have ppos := (exp_pos _).trans_le (p2 rfl)
  refine ⟨inv_nonneg.mpr p0, ?_, fun _ => ?_⟩
  · rw [← e, neg_one_mul, ← sub_eq_neg_add, ← neg_sub, exp_neg]
    exact inv_anti₀ (exp_pos _) (p2 rfl)
  · rw [← e, neg_one_mul, sub_eq_add_neg, ← neg_add, exp_neg]
    exact inv_anti₀ ppos p1

lemma bandDiv (hp : Band α c p g u) (hq : Band α c q h true)
    (j : Grade) (eh : Scale (-1) h j) (e : AddG g j i) :
    Band α c (fun k => p k / q k) i u := by
  simpa only [div_eq_mul_inv, Bool.and_true] using
    bandMul α c p _ g j i u true hp (bandInv α c q h j hq eh) e

lemma bandRpowNN (d : ℝ) (hp : Band α c p g u) (e : Scale d g h) (hd : 0 ≤ d) :
    Band α c (fun k => p k ^ d) h u := by
  obtain ⟨C, hc⟩ := hp
  use d*C
  filter_upwards [hc] with k ⟨p0, p1, p2⟩
  refine ⟨rpow_nonneg p0 _, ?_, fun hu => ?_⟩
  · rw [← e, ← mul_add, mul_comm, exp_mul]
    exact rpow_le_rpow p0 p1 hd
  · rw [← e, ← mul_sub, mul_comm, exp_mul]
    exact rpow_le_rpow (exp_pos _).le (p2 hu) hd

lemma bandRpow (d : ℝ) (hp : Band α c p g true) (e : Scale d g h) :
    Band α c (fun k => p k ^ d) h true := by
  rcases le_total 0 d with hd | hd
  · exact bandRpowNN α c p g h true d hp e hd
  obtain ⟨C, hc⟩ := hp
  use -(d*C)
  filter_upwards [hc] with k ⟨p0, p1, p2⟩
  refine ⟨rpow_nonneg p0 _, ?_, fun _ => ?_⟩
  · rw [← e, ← sub_eq_add_neg, ← mul_sub, mul_comm, exp_mul]
    exact rpow_le_rpow_of_nonpos (exp_pos _) (p2 rfl) hd
  · rw [← e, sub_neg_eq_add, ← mul_add, mul_comm, exp_mul]
    exact rpow_le_rpow_of_nonpos ((exp_pos _).trans_le (p2 rfl)) p1 hd

lemma bandPow (n : ℕ) (hp : Band α c p g u) (e : Scale n g h) :
    Band α c (fun k => p k ^ n) h u := by
  simpa using bandRpowNN α c p g h u n hp e (by positivity)

lemma bandSqrt (hp : Band α c p g u) (e : Scale (1/2) g h) :
    Band α c (fun k => √(p k)) h u := by
  simpa only [sqrt_eq_rpow] using bandRpowNN α c p g h u _ hp e (by norm_num)

lemma bandAdd (hp : Band α c p g u) (hq : Band α c q h v) (e : Below h g) :
    Band α c (fun k => p k + q k) g u := by
  obtain ⟨C, hc⟩ := hp
  obtain ⟨D, hd⟩ := hq
  use max C D + log 2
  filter_upwards [hc, hd, c.tends.eventually e] with k ⟨p0, p1, p2⟩ ⟨q0, q1, _⟩ hk
  have hC := le_max_left C D
  have hD := le_max_right C D
  refine ⟨add_nonneg p0 q0, ?_, fun hu => ?_⟩
  · rw [← add_assoc, exp_add, exp_log (by norm_num : (0:ℝ) < 2), mul_two]
    exact add_le_add (p1.trans (exp_le_exp.mpr (by linarith)))
      (q1.trans (exp_le_exp.mpr (by linarith)))
  · exact (exp_le_exp.mpr (by linarith [log_pos (by norm_num : (1:ℝ) < 2)])).trans
      ((p2 hu).trans (le_add_of_nonneg_right q0))

lemma bandAddR (hp : Band α c p g u) (hq : Band α c q h v) (e : Below g h) :
    Band α c (fun k => p k + q k) h v := by
  simpa only [add_comm (q _)] using bandAdd α c q p h g v u hq hp e

/-! ### Conclusions -/

lemma bandLT (hp : Band α c p g u) (hq : Band α c q h true) (e : Gap g h) :
    ∀ᶠ k in c.l, p k < q k := by
  obtain ⟨C, hc⟩ := hp
  obtain ⟨D, hd⟩ := hq
  unfold Gap Big at e
  have hgap := c.tends.eventually (e.eventually (eventually_gt_atTop (C+D)))
  filter_upwards [hc, hd, hgap] with k ⟨_, p1, _⟩ ⟨_, _, q2⟩ hk
  rw [Pi.sub_apply] at hk
  exact p1.trans_lt ((exp_lt_exp.mpr (by linarith)).trans_le (q2 rfl))

lemma bandLE (hp : Band α c p g u) (hq : Band α c q h true) (e : Gap g h) :
    ∀ᶠ k in c.l, p k ≤ q k :=
  (bandLT α c p q g h u hp hq e).mono fun _ hk => hk.le

lemma bandPos (hp : Band α c p g true) : ∀ᶠ k in c.l, 0 < p k :=
  hp.choose_spec.mono fun _ hk => (exp_pos _).trans_le (hk.2.2 rfl)

lemma bandNonneg (hp : Band α c p g u) : ∀ᶠ k in c.l, 0 ≤ p k :=
  hp.choose_spec.mono fun _ hk => hk.1

lemma bandTop (hp : Band α c p g true) (e : Gap nil g) : Tendsto p c.l atTop := by
  rw [tendsto_atTop]
  intro d
  filter_upwards [bandLE α c _ _ _ _ false (bandWeak α c _ (abs_nonneg d)) hp e] with k hk
  exact (le_abs_self d).trans hk

lemma bandZero (hp : Band α c p g u) (e : Gap g nil) : Tendsto p c.l (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro d hd
    exact (bandNonneg α c p g u hp).mono fun _ hk => hd.trans_le hk
  · intro d hd
    exact bandLT α c p _ g _ u hp (bandConst α c d hd) e

/-! ### Perturbations -/

lemma bandPerturb (hp : Band α c p g true)
    (hq : ∀ᶠ k in c.l, p k / 2 ≤ q k ∧ q k ≤ p k * 2) : Band α c q g true := by
  obtain ⟨C, hc⟩ := hp
  use C + log 2
  filter_upwards [hc, hq] with k ⟨p0, p1, p2⟩ ⟨q1, q2⟩
  have h2 := exp_log (by norm_num : (0:ℝ) < 2)
  refine ⟨by linarith, ?_, fun _ => ?_⟩
  · rw [← add_assoc, exp_add, h2]; linarith
  · rw [← sub_sub, exp_sub, h2]; linarith [p2 rfl]

lemma bandSub (hp : Band α c p g true) (hq : Band α c q h u) (e : Gap h g) :
    Band α c (fun k => p k - q k) g true := by
  apply bandPerturb α c p _ g hp
  have h2 := bandMul α c _ _ _ _ _ _ _
    (bandConst α c _ (by norm_num : (0:ℝ) < 2)) hq (addLeft h)
  filter_upwards [bandLE α c _ _ _ _ _ h2 hp e, bandNonneg α c q h u hq] with k hk hk'
  change 2 * q k ≤ p k at hk
  constructor <;> linarith

lemma bandFloor (hp : Band α c p g true) (e : Gap nil g) :
    Band α c (fun k => (⌊p k⌋₊ : ℝ)) g true := by
  apply bandPerturb α c p _ g hp
  filter_upwards [(bandTop α c p g hp e).eventually (eventually_ge_atTop 2)] with k hk
  have hk0 : 0 ≤ p k := by linarith
  constructor
  · linarith [Nat.lt_floor_add_one (p k)]
  · linarith [Nat.floor_le hk0]

lemma bandCeil (hp : Band α c p g true) (e : Gap nil g) :
    Band α c (fun k => (⌈p k⌉₊ : ℝ)) g true := by
  apply bandPerturb α c p _ g hp
  filter_upwards [(bandTop α c p g hp e).eventually (eventually_ge_atTop 2)] with k hk
  have hk0 : 0 ≤ p k := by linarith
  constructor
  · linarith [Nat.le_ceil (p k)]
  · linarith [Nat.ceil_lt_add_one hk0]

end OAI.Tactic.Langlands.Rapid
