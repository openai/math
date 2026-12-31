module

public import OAI.NumberTheory.Langlands.AR.ApproachBasic
public import OAI.NumberTheory.Langlands.AR.Stationary

/-!
# Stationary strict tracks

Two ticking tracks have **superadditive** gap as a function of window length.
Consequently closeness is equality, so asymptotic specialization to a ticking
track means exact specialization.

We also give a quantitative estimate comparing to any longer length (factor two).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter

variable {C : Ac} [Abel C] [Measured C]

lemma ExactA.gap_cut {A B D : C} {f : Mor A B} {g : Mor B D}
    (h : ExactA f g) (p q : Sb B) :
    gap (f.pull p) (f.pull q) + gap (g.push p) (g.push q) ≤ gap p q := by
  rw [← f.gap_gc, g.gap_gc, f.push_pull, g.pull_push, h.range, add_comm]
  have e := gap_sup_add_gap_inf p g.ker q g.ker
  rw [gap_self, add_zero] at e
  exact (add_le_add (gap_mono_left le_sup_left _) (gap_anti_right inf_le_left _)).trans e

namespace Win

variable {X : Win C}

/-- A stationary strict track. -/
structure Ticking (c : Clock X) (x : Track X) (r : ℝ) : Prop extends Strict X x r where
  exact : Exact X
  move (a b t : ℝ) : c.move t (x a b) = x (a + t) (b + t)

lemma Strict.gap_cut {x y : Track X} {r s} (hx : Strict X x r) (hy : Strict X y s)
    (hX : Exact X) {a b c : ℝ} (ha : a ≤ b) (hb : b ≤ c) :
    gap (x a b) (y a b) + gap (x b c) (y b c) ≤ gap (x a c) (y a c) := by
  rw [← hx.pull ha hb, ← hy.pull ha hb, ← hx.push ha hb, ← hy.push ha hb]
  exact (hX.cut ha hb).exact.gap_cut ..


namespace Ticking

variable {c : Clock X} {x y : Track X} {r s : ℝ} (hx : Ticking c x r) (hy : Ticking c y s)
include hx hy

private lemma gap_move_le (a b t : ℝ) :
    gap (x (a + t) (b + t)) (y (a + t) (b + t)) ≤ gap (x a b) (y a b) := by
  have he (u : Sb (X a b)) : rk (c.move t u) = rk u := c.len_move t u
  rw [← hx.move, ← hy.move, gap, gap, he]
  apply sub_le_sub_left
  rw [← he]
  exact rk_mono (le_inf (c.mono t inf_le_left) (c.mono t inf_le_right))

lemma gap_move (a b t : ℝ) :
    gap (x (a + t) (b + t)) (y (a + t) (b + t)) = gap (x a b) (y a b) :=
  le_antisymm (hx.gap_move_le hy ..)
    (by
      have h := hx.gap_move_le hy (a + t) (b + t) (-t)
      rw [add_neg_cancel_right, add_neg_cancel_right] at h; exact h)

lemma gap_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    gap (x 0 a) (y 0 a) + gap (x 0 b) (y 0 b) ≤ gap (x 0 (a + b)) (y 0 (a + b)) := by
  rw [← hx.gap_move hy 0 b a, zero_add, add_comm b]
  exact hx.toStrict.gap_cut hy.toStrict hx.exact ha (le_add_of_nonneg_right hb)


lemma gap_mul_le {a b : ℝ} (ha : 0 ≤ a) (n : ℕ) (hb : n * a ≤ b) :
    n * gap (x 0 a) (y 0 a) ≤ gap (x 0 b) (y 0 b) := by
  induction n generalizing b with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact gap_nonneg ..
  | succ n ih =>
    have h : (n : ℝ) * a ≤ b - a := by
      rw [Nat.cast_succ, add_mul, one_mul] at hb
      exact le_sub_iff_add_le.mpr hb
    have h' := hx.gap_add hy ((mul_nonneg (Nat.cast_nonneg n) ha).trans h) ha
    rw [sub_add_cancel] at h'
    rw [Nat.cast_succ, add_mul, one_mul]
    exact (add_le_add (ih h) le_rfl).trans h'


lemma gap_le_twice {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    gap (x 0 a) (y 0 a) / a ≤ 2 * (gap (x 0 b) (y 0 b) / b) := by
  have hb := ha.trans_le hab
  let n := ⌊b / a⌋₊
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.one_le_floor_iff _).mpr ((one_le_div ha).mpr hab)
  have h₁ : n * a ≤ b :=
    (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg hb.le ha.le))
  have h₂ : b / a ≤ 2 * n := (Nat.lt_floor_add_one _).le.trans (by linarith only [hn])
  rw [← mul_div_assoc, le_div_iff₀ hb, div_mul_eq_mul_div, mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left h₂ (gap_nonneg ..)).trans ?_
  rw [mul_left_comm, mul_comm (gap ..)]
  exact mul_le_mul_of_nonneg_left (hx.gap_mul_le hy ha.le n h₁) (by norm_num)

lemma dist_le_twice {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    dist (x 0 a) (y 0 a) / a ≤ 2 * (dist (x 0 b) (y 0 b) / b) := by
  simp only [dist_eq_rdist, rdist, add_div, mul_add]
  exact add_le_add (hx.gap_le_twice hy ha hab) (hy.gap_le_twice hx ha hab)


lemma le_of_gap (h : ∀ a ε : ℝ, 0 < ε → ∃ b ≥ a, gap (x 0 b) (y 0 b) / b ≤ ε) :
    x ≤ y := by
  intro a b
  apply gap_nonpos.mp
  rcases le_or_gt b a with hb | hb
  · rw [gap, sub_nonpos]
    refine (rk_mono le_top).trans ?_
    rw [Sb.rk_top, (len C).isZero (hx.exact.zero hb)]
    rw [← Sb.rk_bot (X a b)]
    exact rk_mono bot_le
  have hm := hx.gap_move hy 0 (b - a) a
  rw [zero_add, sub_add_cancel] at hm
  rw [hm]
  rw [← zero_mul (b - a), ← div_le_iff₀ (sub_pos.mpr hb), zero_mul]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨t, ht, ht'⟩ := h (b - a) (ε / 2) (by positivity)
  exact (hx.gap_le_twice hy (sub_pos.mpr hb) ht).trans (by linarith only [ht'])

private lemma le_of_close (h : Close x y) : x ≤ y := by
  refine hx.le_of_gap hy fun a ε hε => ?_
  obtain ⟨t, ht, ht', ht''⟩ := ((eventually_ge_atTop a).and
    ((eventually_ge_atTop 0).and (h.tendsto.eventually (ge_mem_nhds hε)))).exists
  exact ⟨t, ht, (div_le_div_of_nonneg_right (gap_le_rdist ..) ht').trans ht''⟩

lemma eq_of_close (h : Close x y) : x = y :=
  le_antisymm (hx.le_of_close hy h) (hy.le_of_close hx h.symm)

end Ticking

end Win


namespace AR

variable {I : Type} {n : I → ℝ} {R : AR n} {X : R.C}

lemma Stationary.ticking_sp (s : R.Stationary) (v : I) (U : Sb (R.gen X)) :
    Win.Ticking (s.clock v X) (R.sp v U) (rk U) where
  toStrict := R.sp_strict v U
  exact := (R.win_law v X).toExact
  move _ _ _ := s.move_sp ..

lemma Approaches.sp_eq {v : I} {U : Sb (R.gen X)} {x : Win.Track (R.win v X)} {r}
    (h : R.Approaches v U x) {s : R.Stationary} (hx : Win.Ticking (s.clock v X) x r) :
    R.sp v U = x :=
  (s.ticking_sp v U).eq_of_close hx h.close

end AR

end OAI.NumberTheory.Langlands
