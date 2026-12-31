module

public import OAI.NumberTheory.Langlands.GradingUniform
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import OAI.NumberTheory.Langlands.GradeSys.Pi
import Mathlib.Tactic.Linarith

/-!
# Drift across the layers of a subdivision

The raw cuts obtained on the various layers are antitone in layer index. Moreover
applying a fixed narrower layer to each of them, the resulting cuts are antitone
even as the offset is varied independently within each layer. It follows that on
average, varying the offset costs only mass divided by the layer count.

One consequence is a uniform error bound when comparing the rank inside a relative
prefix of each layer with the linear expectation. The average profile differs from
linear by at most mass / layer count: the error is approximately midpoint-affine
by comparison with an offset.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GradeSys

private theorem drift_aux {M : ℝ} {n : ℕ} (hn : 0 < n) (f g : Fin n → ℝ)
    (h₁ : ∀ i, f i ≤ M) (h₂ : ∀ i, 0 ≤ g i) (h : ∀ i j, i < j → f j ≤ g i) :
    ∑ i, (f i - g i) ≤ M := by
  cases n with
  | zero => exact False.elim ((lt_irrefl 0) hn)
  | succ n =>
    rw [Finset.sum_sub_distrib, Fin.sum_univ_succ f, Fin.sum_univ_castSucc g]
    have hle : ∑ i : Fin n, f i.succ ≤ ∑ i : Fin n, g i.castSucc :=
      Finset.sum_le_sum (fun i _ => h _ _ (Nat.lt_succ_self _))
    linarith only [hle, h₁ 0, h₂ (Fin.last n)]

variable (S : GradeSys) {w v u : PosReal} {n : ℕ+}

theorem drift_uGrade (h : WidthEq w v n) (x : S.win w) {a b : ℝ}
    (ha : Fits v a u) (hb : Fits v b u) :
    (Shares.uniform n).avg (fun i =>
      rk (S.layer a u (S.uGrade v n x i).val) -
        rk (S.layer b u (S.uGrade v n x i).val)) ≤
    ((n : ℕ) : ℝ)⁻¹ * S.mass := by
  rw [Shares.avg_uniform]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  apply drift_aux n.pos _ _ (fun _ => (rk_mono le_top).trans (S.rk_top u).le)
    (fun _ => rk_nonneg _)
  intro i j hij
  rw [val_uGrade, val_uGrade, S.layer_layer (h.fits i) hb, S.layer_layer (h.fits j) ha]
  apply rk_mono
  refine S.layer_anti ((h.fits i).comp hb) ((h.fits j).comp ha) ?_ x
  have hij' : (i : ℕ) + (1 : ℝ) ≤ (j : ℕ) := by
    exact_mod_cast (show (i : ℕ) + 1 ≤ (j : ℕ) from hij)
  linarith only [mul_le_mul_of_nonneg_right hij' v.property.le, hb.start_lt, ha.nonneg]

private theorem midpoint_bound {v : PosReal} (f : ℝ → ℝ) (hf : f 0 = 0) (hv : f v = 0)
    {M ε : ℝ} (he : 0 ≤ ε) (hb : ∀ x : ℝ, 0 ≤ x → x ≤ v → |f x| ≤ M)
    (h : ∀ x d : ℝ, 0 < d → d ≤ x → x + d ≤ v →
      |2 * f x - f (x - d) - f (x + d)| ≤ ε)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ v) :
    |f t| ≤ ε := by
  let s := (fun x => |f x|) '' Set.Icc 0 (v : ℝ)
  have hs : BddAbove s := ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact hb x hx.1 hx.2⟩
  have hle (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ v) : |f x| ≤ sSup s :=
    le_csSup hs ⟨x, ⟨hx, hx'⟩, rfl⟩
  have hp : 0 ≤ (ε + sSup s) / 2 :=
    div_nonneg (add_nonneg he ((abs_nonneg _).trans (hle t ht ht'))) zero_le_two
  have hs' : sSup s ≤ (ε + sSup s) / 2 := by
    refine csSup_le ⟨_, t, ⟨ht, ht'⟩, rfl⟩ ?_
    rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
    change |f x| ≤ _
    rcases hx.eq_or_lt with rfl|hx
    · rwa [hf, abs_zero]
    rcases hx'.eq_or_lt with rfl|hx'
    · rwa [hv, abs_zero]
    have key {a : ℝ} (ha : |a| ≤ sSup s) (e : |2 * f x - a| ≤ ε) :
        |f x| ≤ (ε + sSup s) / 2 := by
      apply abs_le.mpr
      constructor <;> linarith only [abs_le.mp ha, abs_le.mp e]
    rcases le_total (x + x) (v : ℝ) with h' | h'
    · have e := h x x hx le_rfl h'
      rw [sub_self, hf, sub_zero] at e
      have r := hle (x + x) (add_nonneg hx.le hx.le) h'
      exact key r e
    · have hd : v.val - x ≤ x := by linarith
      have hd' : 0 < v.val - x := sub_pos.mpr hx'
      have e := h x _ hd' hd (by rw [add_sub_cancel])
      rw [add_sub_cancel, hv, sub_zero] at e
      have r := hle (x - (v.val - x)) (sub_nonneg.mpr hd) (by linarith)
      exact key r e
  linarith only [hs', hle t ht ht']

-- Cumulative length defect when layers drift little.
private theorem cum_bound (x : S.win v) {ε : ℝ} (he : 0 ≤ ε)
    (hd : ∀ {u a b}, Fits v a u → Fits v b u →
      rk (S.layer a u x) - rk (S.layer b u x) ≤ ε)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    |rk (x ⊓ S.pref v (q * v.val)) - q * rk x| ≤ ε := by
  apply le_of_mul_le_mul_left _ v.property
  rw [← abs_of_pos v.property, ← abs_mul]
  -- Rewrite into unnormalized units.

  rw [abs_of_pos v.property, mul_sub, ← mul_assoc, mul_comm v.val q]
  let f (t : ℝ) := S.cum x t - t * rk x
  refine midpoint_bound (v := v) (M := v.val * rk x) f (by simp [f]) (by simp [f])
    (mul_nonneg v.property.le he) ?_ ?_ _
    (mul_nonneg hq v.property.le) (mul_le_of_le_one_left v.property.le hq')
  · intro t ht ht'
    exact abs_sub_le_iff.mpr
      ⟨(sub_le_self _ (mul_nonneg ht (rk_nonneg x))).trans (S.cum_le x t),
        (sub_le_self _ (S.cum_nonneg x t)).trans
          (mul_le_mul_of_nonneg_right ht' (rk_nonneg x))⟩
  · intro t d hp ht hv
    let u : PosReal := ⟨d, hp⟩
    have h₁ : Fits v t u := ⟨hp.le.trans ht, hv⟩
    have h₂ : Fits v (t - d) u :=
      ⟨sub_nonneg.mpr ht, by change t - d + d ≤ v.val; linarith only [hv, hp]⟩
    have e : 2 * f t - f (t - d) - f (t + d) =
        d * (rk (S.layer (t - d) u x) - rk (S.layer t u x)) := by
      change _ = u.val * _
      rw [mul_sub u.val, S.len_layer_eq h₂, S.len_layer_eq h₁]
      change _ = (S.cum x (t - d + d) - _) - (S.cum x (t + d) - _)
      rw [sub_add_cancel]
      dsimp only [f]
      ring
    rw [e, abs_mul, abs_of_pos hp]
    exact mul_le_mul h₁.width_le (abs_sub_le_iff.mpr ⟨hd h₂ h₁, hd h₁ h₂⟩)
      (abs_nonneg _) v.property.le

/-- Uniform flatness estimate for cuts obtained by grading. -/
theorem flat_error (h : WidthEq w v n) (x : S.win w) {q : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1) :
    |rk (S.uGrade v n x ⊓ (Shares.uniform n).vec (fun _ => S.pref v (q * v.val))) -
      q * rk (S.uGrade v n x)| ≤
    ((n : ℕ) : ℝ)⁻¹ * S.mass := by
  let B := Shares.uniform n
  apply (S.power B).cum_bound (S.uGrade v n x)
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) S.mass_nonneg) _ hq hq'
  intro u a b ha hb
  let y (t : ℝ) : B.Power (S.win u) := (S.power B).layer t u (S.uGrade v n x)
  change rk (y a) - rk (y b) ≤ _
  rw [B.rk_power, B.rk_power, Shares.avg, Shares.avg, ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  exact S.drift_uGrade h x ha hb

/-- The layers of a prefix are top or bottom with at most one exception. -/
theorem pref_pure_pair (h : WidthEq w v n) (t : ℝ) {i j : Fin n} (hij : i < j) :
    (S.uGrade v n (S.pref w t) i).val = ⊤ ∨
    (S.uGrade v n (S.pref w t) j).val = ⊥ := by
  rw [val_uGrade, val_uGrade, S.layer_pref (h.fits i), S.layer_pref (h.fits j)]
  rcases le_total t ((j : ℕ) * v.val) with ht | ht
  · right
    exact S.pref_of_nonpos (sub_nonpos.mpr ht)
  left
  apply S.pref_of_ge
  have hij' : (i : ℕ) + (1 : ℝ) ≤ (j : ℕ) := by
    exact_mod_cast (show (i : ℕ) + 1 ≤ (j : ℕ) from hij)
  linarith only [ht, mul_le_mul_of_nonneg_right hij' v.property.le]

private theorem sum_one_bad {m : ℕ} {M : ℝ} (hM : 0 ≤ M) (f : Fin m → ℝ)
    (hle : ∀ i, f i ≤ M) (hp : ∀ i j, i < j → f i = 0 ∨ f j = 0) :
    ∑ i, f i ≤ M := by
  by_cases h : ∀ i, f i = 0
  · simpa only [h, Finset.sum_const_zero] using show 0 ≤ M from hM
  push Not at h
  obtain ⟨i, hi⟩ := h
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · exact hle i
  intro j _ hji
  rcases lt_or_gt_of_ne hji with h|h
  · exact (hp j i h).resolve_right hi
  · exact (hp i j h).resolve_left hi

/-- A graded prefix behaves almost like a scalar when the width ratio is large:
the obstruction to distributivity is bounded in rank. -/
theorem pref_distrib_error (h : WidthEq w v n) (t : ℝ)
    (y z : (Shares.uniform n).Power (S.win v)) :
    let x := S.uGrade v n (S.pref w t)
    gap ((x ⊔ z) ⊓ (y ⊔ z)) (x ⊓ y ⊔ z) ≤ ((n : ℕ) : ℝ)⁻¹ * S.mass := by
  intro x
  rw [Shares.gap_power, Shares.avg_uniform]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  simp only [Pi.inf_apply, Pi.sup_apply, Weight.val_inf, Weight.val_sup]
  apply sum_one_bad S.mass_nonneg
  · intro i
    exact (sub_le_self _ (rk_nonneg _)).trans ((rk_mono le_top).trans (S.rk_top v).le)
  · intro i j hij
    rcases S.pref_pure_pair h t hij with hi|hj
    · left
      change (x i).val = ⊤ at hi
      simp [hi]
    · right
      change (x j).val = ⊥ at hj
      simp [hj]

end OAI.NumberTheory.Langlands.GradeSys
