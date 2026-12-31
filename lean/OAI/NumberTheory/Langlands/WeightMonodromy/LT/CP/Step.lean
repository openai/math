module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.CP.Barrier
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Inductive step for the growth bound
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.CP

open _root_.Filter Real
open Incidence.Packets

variable {I : Type} {U : UFrame I} {T : I → ℝ}

open Incidence.Packets.Height

variable {w : FinPlace ℚ → ℝ}

variable {D : ℝ}

private theorem early (big : Tendsto T U.f atTop) (env : Envelope w D)
    {α : ℝ} (hα : 0 < α) (pay : α*D ≤ 1/2) :
    ∀ᶠ i in U.f, ∀ p, |log p.q - (T i)^α| ≤ 5 → w p ≤ exp √(T i) := by
  have grow := (tendsto_rpow_atTop hα).comp big
  filter_upwards [big.eventually (eventually_ge_atTop 1),
    grow.eventually env, grow.eventually (eventually_ge_atTop 5)] with i hi ample hi' p h
  dsimp at hi'
  refine (ample p (by dsimp; linarith [(abs_le.mp h).2])).trans (exp_le_exp.mpr ?_)
  dsimp
  rw [← rpow_mul (by positivity), sqrt_eq_rpow]
  exact rpow_le_rpow_of_exponent_le hi pay

private def Earlier (w : FinPlace ℚ → ℝ) (t C A : ℝ) :=
  ∀ y ∈ Set.Icc (t/3) (2*t/3), Bound w y 5 C A

/-- Localized application of four comparisons then propagation,
counting unit log-house bins above the barrier. -/
private def Batch (w : FinPlace ℚ → ℝ) (D A t T : ℝ) : Prop :=
  ∀ C ≥ 8, Earlier w t C A → ∀ u : Finset (FinPlace ℚ),
  (∀ p ∈ u, log p.q ∈ Set.Icc (T+1) (T+1 + 1/(2*t))) →
  (∀ p ∈ u, exp (C*profile t) < w p) →
  mass u ≤ bins ((2*t)^D) 1 * exp (-2*A*t)

private theorem count {t T D A : ℝ} (tall : 3 ≤ T) (cmp : t/2 ≤ T ∧ T ≤ 2*t)
    (floor : t/2 ≤ profile t)
    (top : ∀ p, log p.q ≤ 2*T → w p ≤ exp (T^D)) (hD : 0 < D) (hA : 0 < A)
    (sweep : Swept w D (4*A) T)
    (quiet : ∀ C ≥ 8, Earlier w t C A → ∀ W ≥ C*profile t, 2*T ≤ W → Quiet w T (edge T W)) :
    Batch w D A t T := by
  intro C hC prev u time price
  have tp : 0 < t := by linarith [cmp.2]
  have width := one_div_le_one_div_of_le (by linarith : 0 < T) cmp.2
  have low : 2*T ≤ C*profile t := by
    linear_combination 2*cmp.2 + C*floor + (t/2)*hC
  have len : T^D - C*profile t ≤ (2*t)^D :=
    (sub_le_self _ (by linarith)).trans (rpow_le_rpow (by positivity) cmp.2 hD.le)
  have wp p (hp : p ∈ u) := (exp_pos _).trans (price p hp)
  refine sift (fun p => log (w p)) _ _ _ len one_pos (by positivity) ?_ ?_
  · intro p hp
    refine ⟨(le_log_iff_exp_le (wp p hp)).mpr (price p hp).le,
      (log_le_iff_le_exp (wp p hp)).mpr (top p ?_)⟩
    have small : 1/T ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith [(time p hp).2]

  intro W in_bin v sub win
  have Wlo := low.trans in_bin.1
  have small := quiet C hC prev W in_bin.1 Wlo
  have strike : Strike w T W v := by
    intro p hp
    have ts := time _ (sub hp)
    exact ⟨⟨ts.1, ts.2.trans (by linarith)⟩,
      (le_log_iff_exp_le (wp p (sub hp))).mp (win _ hp).1,
      (log_le_iff_le_exp (wp p (sub hp))).mp (win _ hp).2⟩
  exact (sweep W (by linarith) in_bin.2 small v strike).trans
    (exp_le_exp.mpr (by linear_combination 4*A*cmp.1))

private theorem batches (env : Envelope w D) (hD : 0 < D) (h : NoSample w)
    {A : ℝ} (hA : 0 < A) (sp : ∀ᶠ T in atTop, Swept w D (4*A) T) (R : ℝ) :
    ∀ᶠ t in atTop, ∀ T, |T-t| ≤ R → Batch w D A t T := by
  let α := 1/(2+2*D)
  have pos : 0 < α := by unfold α; positivity
  have α2 : α ≤ 1/2 := by
    unfold α; rw [div_le_iff₀ (by positivity)]; linarith
  have pay : α*D ≤ 1/2 := by
    unfold α; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
  refine at_top_via_huge ?_
  intro U t top bad
  push Not at bad
  simp only [U.eventually_exists, eventually_and] at bad
  obtain ⟨T, near, bad⟩ := bad
  have ht := huge top
  have size : Tendsto T U.f atTop := by
    refine tendsto_atTop.mpr fun a => ?_
    growth [ht, near]
  have compare : ∀ᶠ i in U.f, t i/2 ≤ T i ∧ T i ≤ 2*t i := by
    rw [eventually_and]
    constructor <;> growth [ht, near]
  have safe : ∀ᶠ i in U.f, exp (-A*mid α (T i)) ≤ (√(T i))⁻¹ := by
    growth [ht, compare, mid_range ht near α2, hA]

  suffices ok : ∀ᶠ i in U.f, Batch w D A (t i) (T i) by
    obtain ⟨_, g,b⟩ := (ok.and bad).exists
    exact b g
  filter_upwards [size.eventually (eventually_ge_atTop 3), size.eventually sp,
    size.eventually (h.quiet pos (by linarith) D hD), size.eventually env,
    early size env pos pay, profile_lower ht, mid_range ht near α2,
    gap ht near α2, size.eventually half_ok, compare, safe]
    with i tall sweep quiet top cheap floor middle gap half cmp safe
  apply count tall cmp floor top hD hA sweep
  intro C hC prev W lo Wlo
  have entry : T i ≤ edge (T i) W := by
    have : 0 ≤ W := by linarith
    rw [edge_half, half_eq]
    linear_combination 2*W*half + Wlo/2
  obtain ⟨r, cost, earlier⟩ := prev _ middle
  exact quiet _ entry cheap r (cost.trans safe)
    (fun p near nr => (earlier p near nr).trans
      (exp_le_exp.mpr (gap C (by linarith) _ lo)))
    (fun p loc => top p (by linarith [loc.2]))

/-- Step of the recurrence; now count short time bins in a bounded interval. -/
public theorem step (env : Envelope w D) (hD : 0 < D) (h : NoSample w)
    {A : ℝ} (hA : 0 < A) (sp : ∀ᶠ T in atTop, Swept w D (4*A) T) (R : ℝ) :
    ∀ᶠ t in atTop, ∀ C ≥ 8,
      (∀ y ∈ Set.Icc (t/3) (2*t/3), Bound w y 5 C A) →
      Bound w t R C A := by
  have budget : ∀ᶠ t in atTop,
      bins (2*(|R|+1)) (1/(2*t)) * (bins ((2*t)^D) 1 * exp (-2*A*t)) ≤ exp (-A*t) := by
    have slack : ∀ᶠ t in atTop,
        bins (2*(|R|+1)) (1/(2*t)) * (bins ((2*t)^D) 1 * exp (-A*t)) ≤ 1 :=
      late fun top => by growth unfold [bins] [huge top, hA, hD, abs_nonneg R]
    filter_upwards [slack] with t hd
    rw [show -2*A*t = -A*t + -A*t by ring, exp_add]
    linear_combination exp (-A*t)*hd

  filter_upwards [batches env hD h hA sp (|R|+1), budget, eventually_gt_atTop 0]
    with t batch paid tp C hc prev
  let u := ((PNT.ideals ℚ).window (Set.Icc (t-R) (t+R))).filter (fun p => exp (C*profile t) < w p)
  have mem p : p ∈ u ↔ |log p.q - t| ≤ R ∧ exp (C*profile t) < w p := by
    rw [Finset.mem_filter, (PNT.ideals ℚ).mem_window bddAbove_Icc, Set.mem_Icc,
      abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add', sub_le_iff_le_add]
    exact and_congr_left fun _ => and_comm
  refine ⟨u, le_trans ?_ paid, fun p hp out => le_of_not_gt fun g =>
    out ((mem _).mpr ⟨hp, g⟩)⟩
  refine sift (fun p => log p.q - 1) (t-(|R|+1)) (t+(|R|+1)) _
    (le_of_eq (by ring)) (by positivity) (mul_nonneg (bins_pos ..).le (exp_pos _).le) ?_ ?_
  · intro p hp
    obtain ⟨lo, hi⟩ := abs_le.mp ((mem p).mp hp).1
    constructor <;> linarith [le_abs_self R]
  intro T near v sub win
  refine batch T (by rw [abs_le]; constructor <;> linarith [near.1, near.2]) C hc prev v
    (fun p hp => ?_) (fun p hp => ((mem p).mp (sub hp)).2)
  constructor <;> linarith [(win p hp).1,(win p hp).2]

public theorem all_bounds (env : Envelope w D) (hD : 0 < D) (h : NoSample w) (sweep : Sweep w) :
    ∃ C ≥ 8, ∃ A > 0, ∀ R : ℝ, ∀ᶠ t in atTop, Bound w t R C A := by
  have low : ∀ᶠ t in atTop, t/2 ≤ profile t :=
    late fun top => profile_lower (huge top)
  obtain ⟨c,hc,sp⟩ := sweep D
  let A := c/4
  have hA : 0 < A := by unfold A; positivity
  rw [show c = 4*A by unfold A; ring] at sp
  obtain ⟨J, hJ⟩ := eventually_atTop.mp ((eventually_ge_atTop 10).and
    (low.and (env.and (step env hD h hA sp 5))))
  have ten := (hJ J le_rfl).1
  let C := max 8 ((3*J)^D)
  have hc : 8 ≤ C := le_max_left ..
  have base : ∀ (n : ℕ), ∀ t ≥ J, t ≤ n → Bound w t 5 C A := by
    intro n
    induction n with
    | zero =>
      intro t jt t0
      simp at t0
      linarith
    | succ n ih =>
      intro t jt tn
      obtain ⟨ten, below, top, rule⟩ := hJ t jt
      by_cases big : 3*J ≤ t
      · refine rule C hc fun y my => ih y (by linarith [my.1]) ?_
        push_cast at tn
        linarith [my.2]
      · refine ⟨∅, ?_, fun p near _ =>
          (top p (by linarith [(abs_le.mp near).2])).trans (exp_le_exp.mpr ?_)⟩
        · rw [mass, Finset.sum_empty]
          positivity
        · exact (rpow_le_rpow (by positivity) (le_of_not_ge big) hD.le).trans
            ((le_max_right ..).trans (le_mul_of_one_le_right (show 0 ≤ C by linarith) (by linarith)))
  refine ⟨C, hc, A, hA, fun R => ?_⟩
  filter_upwards [step env hD h hA sp R, eventually_ge_atTop (3*J)] with t rule big
  exact rule C hc fun y my => base ⌈y⌉₊ y (by linarith [my.1]) (Nat.le_ceil y)

@[expose] public def TightHeight (w : FinPlace ℚ → ℝ) : Prop :=
  ∃ C ≥ 0, ∃ S : Set (FinPlace ℚ),
    (∀ p ∈ S, w p ≤ exp (C*log p.q)) ∧
    ∃ A > 0, ∀ R : ℝ, ∀ᶠ t in atTop, missingMass S t R ≤ exp (-A*t)

public theorem tight (env : Envelope w D) (hD : 0 < D) (h : NoSample w) (sweep : Sweep w) :
    TightHeight w := by
  obtain ⟨C, hC, A, hA, bounds⟩ := all_bounds env hD h sweep
  let S := {p | w p ≤ exp (2*C*log p.q)}
  refine ⟨2*C, by linarith, S, fun _ g => g, A, hA, fun R => ?_⟩
  filter_upwards [bounds R,
    eventually_gt_atTop 1, eventually_ge_atTop (2*R)] with t b ht hr
  obtain ⟨u, cost, good⟩ := b
  rw [missingMass_eq_sum]
  refine le_trans ?_ cost
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ =>
    div_nonneg (log_nonneg (by exact_mod_cast p.one_lt_q.le)) (by positivity))
  intro p hp
  obtain ⟨range, _, bad⟩ := mem_missingWindow.mp hp
  by_contra hpu
  refine bad ((good p (abs_le.mpr (by constructor <;> linarith [range.1, range.2])) hpu).trans
    (exp_le_exp.mpr ?_))
  rw [mul_right_comm, mul_comm _ C]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  have := log_pos ht
  exact (sub_le_self t (by positivity : 0 ≤ t/log t)).trans (by linarith [range.1])

end OAI.NumberTheory.Langlands.WeightMonodromy.LT.CP
