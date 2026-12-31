module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Geometry
public import OAI.NumberTheory.Langlands.WeightMonodromy.Echo.EchoAPI
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Cascades

Steps in a sequence of nested echo rectangles (such as kernels of
successive powers of a letter). Length formulas, apartment computation
of distance, critical ramp equality criterion. In particular derives
most of slots geometry from local rectangle statements.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Echo

open EN MeasureTheory

/-- Additional echo calculus interface, needed to derive slots geometry. -/
class Cuts (G : Geo finiteKit) : Prop where
  split {R} [AddCommGroup R] (P : Echo G R) {t : ℝ} (ht : 0 ≤ t) :
    (P.trim t).len + (P.drop t).len = P.len
  dist_sq {R} [AddCommGroup R] {P Q : Echo G R} (le : Q ≤ P)
    {T : Type} [AddCommGroup T] [Finite T] {p : R →+ T} {e e'}
    (r : P.Rep p e) (r' : Q.Rep p e') :
    dist e.state e'.state ^ 2 = 2 * ∫ t in Set.Ioi (0:ℝ), (P.drop t ⊔ Q).len - Q.len
  int_len {R} [AddCommGroup R] (P : Echo G R) :
    IntegrableOn (fun t => (P.drop t).len) (Set.Ioi (0:ℝ))

variable {G : Geo finiteKit} {R : Type} [AddCommGroup R] [API G]
variable {P Q : Echo G R} {t : ℝ}

lemma trim_mono (ht : 0 ≤ t) : Monotone (trim t : Echo G R → _) :=
  fun P _ le => le_trim ((trim_le P ht).trans le) (trim_bound P ht)

lemma drop_mono (ht : 0 ≤ t) : Monotone (drop t : Echo G R → _) := by
  intro P Q le
  apply le_of_reads
  intro _ _ _ hx
  rw [(facts P).drop_reads ht hx, (facts Q).drop_reads ht hx]
  exact fun r => r.mono le

lemma sup_drop (P Q : Echo G R) (ht : 0 ≤ t) :
    (P ⊔ Q).drop t = P.drop t ⊔ Q.drop t := by
  refine le_antisymm (le_of_reads ?_)
    (sup_le (drop_mono ht le_sup_left) (drop_mono ht le_sup_right))
  intro _ _ _ hx
  rw [(facts (P ⊔ Q)).drop_reads ht hx, reads_sup, reads_sup,
    (facts P).drop_reads ht hx, (facts Q).drop_reads ht hx]
  exact id

lemma bot_drop (ht : 0 ≤ t) : drop t (⊥ : Echo G R) = ⊥ :=
  bot_unique ((facts _).drop_le ht)

lemma pull_drop {S : Type} [AddCommGroup S] (P : Echo G R) (f : S →+ R)
    (ht : 0 ≤ t) : (P.pull f).drop t = (P.drop t).pull f := by
  ext A x g
  by_cases hx : LowAll x 0
  · rw [(facts (P.pull f)).drop_reads ht hx, reads_pull, reads_pull, (facts P).drop_reads ht hx]
  · exact iff_of_true (reads_of_not_low hx) (reads_of_not_low hx)

variable [Cuts G]

lemma Bound.drop (h : P.Bound t) : P.drop t = ⊥ := by
  refine (eq_of_le_len bot_le ?_).symm
  have h₁ := Cuts.split P h.1
  rw [le_antisymm (trim_le P h.1) (le_trim le_rfl h), add_eq_left, ← len_bot (G := G) (R := R)]
    at h₁
  exact h₁.le

lemma combine (ht : 0 ≤ t)
    (a : (P ⊔ Q).trim t ≤ Q) (b : P.drop t ≤ Q.drop t) : P ≤ Q := by
  have c := le_trim a (trim_bound _ ht)
  apply sup_eq_right.mp
  refine (eq_of_le_len le_sup_right ?_).symm
  rw [← Cuts.split (P ⊔ Q) ht, ← Cuts.split Q ht, sup_drop _ _ ht, sup_eq_right.mpr b]
  exact add_le_add_left (len_strictMono.monotone c) _

lemma sq_eq (P : Echo G R) : P.sq = 2 * ∫ t in Set.Ioi (0:ℝ), (P.drop t).len := by
  have r := P.display_rep
  have h := Cuts.dist_sq bot_le r (rep_bot r.surj)
  rw [Em.state_c, anchor_zero, r.details.sq_eq] at h
  simpa only [len_bot, sup_bot_eq, sub_zero] using h

/-- A sequence of increasing rectangles, with constant rank increment m. -/
structure Cascade (b : ℕ → ℝ → Echo G R) (m : ℝ) : Prop where
  bound (n t) : (b n t).Bound (max t 0)
  mono {i j s t} : i ≤ j → s ≤ t → b i s ≤ b j t
  len (n t) : (b n t).len = m * n * max t 0
  drop (n s) {t : ℝ} : 0 ≤ t → (b n s).drop t = b n (s-t)

def stair (b : ℕ → ℝ → Echo G R) (n : ℕ) (t : ℕ → ℝ) : Echo G R :=
  (Finset.range n).sup (fun i => b (i+1) (t i))

omit [Cuts G] [API G] in
lemma stair_le {b : ℕ → ℝ → Echo G R} {n : ℕ} {t : ℕ → ℝ} :
    stair b n t ≤ P ↔ ∀ i < n, b (i+1) (t i) ≤ P := by simp [stair]

omit [Cuts G] [API G] in
lemma stair_succ (b : ℕ → ℝ → Echo G R) (n : ℕ) (t : ℕ → ℝ) :
    stair b (n+1) t = b (n+1) (t n) ⊔ stair b n t := by
  rw [stair, Finset.range_add_one, Finset.sup_insert]; rfl

namespace Cascade

variable {b : ℕ → ℝ → Echo G R} {m : ℝ} (h : Cascade b m)
include h

section
omit [Cuts G]

omit [API G] in
lemma cold (n) {s : ℝ} (hs : s ≤ 0) : b n s = ⊥ := by
  apply bound_zero.mp; simpa only [max_eq_right hs] using h.bound n s

omit [API G] in
lemma mono' {i j : ℕ} {s t : ℝ} (hi : i ≤ j) (hs : s ≤ max t 0) :
    b i s ≤ b j t := by
  rcases le_max_iff.mp hs with h'|h'
  · exact h.mono hi h'
  · rw [h.cold _ h']; exact bot_le

lemma zero (t) : b 0 t = ⊥ :=
  (eq_of_le_len bot_le (by simp [h.len, len_bot])).symm

omit [API G] in
lemma stair_upper (n) (f : ℕ → ℝ) {t : ℝ} (ht : ∀ i < n, f i ≤ t) :
    stair b n f ≤ b n t :=
  stair_le.mpr fun _ hi => h.mono hi (ht _ hi)

lemma stair_lower (n) (f : ℕ → ℝ) {t : ℝ} (ht : ∀ i < n, t ≤ max (f i) 0) :
    b n t ≤ stair b n f := by
  cases n with
  | zero => rw [h.zero]; exact bot_le
  | succ n => rw [stair_succ]; exact le_sup_of_le_left (h.mono' le_rfl (ht n (by omega)))

lemma stair_const (n t) : stair b n (fun _ => t) = b n t :=
  le_antisymm (h.stair_upper _ _ fun _ _ => le_rfl)
    (h.stair_lower _ _ fun _ _ => le_max_left _ _)

omit [API G] in
lemma stair_mono (n) {f g : ℕ → ℝ} (le : ∀ i < n, f i ≤ max (g i) 0) :
    stair b n f ≤ stair b n g :=
  Finset.sup_mono_fun fun i hi => h.mono' le_rfl (le i (Finset.mem_range.mp hi))

omit [API G] in
lemma stair_sup (n f g) : stair b n f ⊔ stair b n g = stair b n (fun i => max (f i) (g i)) := by
  rw [stair, stair, stair, ← Finset.sup_sup]
  refine Finset.sup_congr rfl fun i _ => ?_
  simp only [Pi.sup_apply]
  rcases le_total (f i) (g i) with hi|hi
  · rw [max_eq_right hi, sup_eq_right.mpr (h.mono le_rfl hi)]
  · rw [max_eq_left hi, sup_eq_left.mpr (h.mono le_rfl hi)]

lemma stair_drop (n f) {t : ℝ} (ht : 0 ≤ t) :
    (stair b n f).drop t = stair b n (fun i => f i - t) := by
  induction n with
  | zero => simp [stair, bot_drop ht]
  | succ n ih => rw [stair_succ, stair_succ, sup_drop _ _ ht, h.drop _ _ ht, ih]

end

lemma trim (n s) {t : ℝ} (ht : 0 ≤ t) :
    (b n s).trim t = b n (min s t) := by
  have le := le_trim (h.mono le_rfl (min_le_left s t))
    ((h.bound n _).up (max_le (min_le_right s t) ht))
  refine (eq_of_le_len le (le_of_eq ?_)).symm
  rw [eq_sub_of_add_eq (Cuts.split (b n s) ht), h.drop _ _ ht, h.len, h.len, h.len,
    ← mul_sub]
  congr 1
  grind

lemma stair_trim_low (n f) {t : ℝ} (ht : 0 ≤ t) (low : ∀ i < n, t ≤ max (f i) 0) :
    (stair b n f).trim t = b n t := by
  refine le_antisymm ?_ (le_trim (h.stair_lower _ _ low) ?_)
  · obtain ⟨s, hs⟩ := ((Set.finite_Iio n).image f).bddAbove
    have h₁ := trim_mono ht (h.stair_upper n f (t := s) fun i hi => hs ⟨i,hi,rfl⟩)
    rw [h.trim _ _ ht] at h₁
    exact h₁.trans (h.mono le_rfl (min_le_right ..))
  · simpa only [max_eq_left ht] using h.bound n t

variable {n : ℕ} {f : ℕ → ℝ}

lemma stair_len (hf : AntitoneOn f (Set.Iio n)) :
    (stair b n f).len = m * ∑ i ∈ Finset.range n, max (f i) 0 := by
  induction n with
  | zero => simp [stair, len_bot]
  | succ n ih =>
    have h₀ := ih (hf.mono (Set.Iio_subset_Iio (Nat.le_succ n)))
    let t := max (f n) 0
    have ht : 0 ≤ t := le_max_right _ _
    have low : ∀ i < n+1, t ≤ max (f i) 0 :=
      fun _ hi => max_le_max (hf hi (by simp) (Nat.le_of_lt_succ hi)) le_rfl
    have h₁ := Cuts.split (stair b n f) ht
    rw [h.stair_trim_low _ _ ht (fun i hi => low i (by omega)), h.len, max_eq_left ht, h₀] at h₁
    rw [← Cuts.split (stair b (n+1) f) ht, h.stair_trim_low _ _ ht low, stair_succ,
      sup_drop _ _ ht, (h.bound (n+1) (f n)).drop, bot_sup_eq,
      h.len, max_eq_left ht, Nat.cast_succ, Finset.sum_range_succ, ← show t = max (f n) 0 from rfl]
    linear_combination h₁

lemma stair_trim (hf : AntitoneOn f (Set.Iio n)) {t : ℝ} (ht : 0 ≤ t) :
    (stair b n f).trim t = stair b n (fun i => min (f i) t) := by
  have h₁ : (b n t).Bound t := by simpa only [max_eq_left ht] using h.bound n t
  refine (eq_of_le_len (le_trim (h.stair_mono _ fun _ _ => (min_le_left ..).trans (le_max_left ..))
    (h₁.mono (h.stair_upper _ _ fun _ _ => min_le_right ..))) (le_of_eq ?_)).symm
  have hf₁ : AntitoneOn (fun i => min (f i) t) (Set.Iio n) :=
    fun _ hi _ hj e => min_le_min (hf hi hj e) le_rfl
  have hf₂ : AntitoneOn (fun i => f i - t) (Set.Iio n) :=
    fun _ hi _ hj e => sub_le_sub (hf hi hj e) le_rfl
  rw [eq_sub_of_add_eq (Cuts.split (stair b n f) ht), h.stair_drop _ _ ht, h.stair_len hf,
    h.stair_len hf₂, h.stair_len hf₁, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by grind

omit h in
private lemma triangle (x : ℝ) (hx : 0 ≤ x) :
    IntegrableOn (fun t => max (x-t) 0) (Set.Ioi (0:ℝ)) ∧
      ∫ t in Set.Ioi (0:ℝ), max (x-t) 0 = x^2/2 := by
  let f (t : ℝ) := x - t
  let I := Set.Ioc 0 x
  have hI : MeasurableSet I := measurableSet_Ioc
  have hf : Continuous f := continuous_const.sub continuous_id
  have hf' := hf.integrableOn_Icc (μ := volume) (a := 0) (b := x)
  have hf₁ : Integrable (I.indicator f) :=
    (integrable_indicator_iff hI).mpr (hf'.mono_set Set.Ioc_subset_Icc_self)
  have e : (Set.Ioi (0:ℝ)).indicator (fun t => max (x-t) 0) = I.indicator f := by
    ext; simp only [Set.indicator, Set.mem_Ioi, I, Set.mem_Ioc, f]; grind
  rw [← integrable_indicator_iff measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioi, e, integral_indicator hI]
  refine ⟨hf₁, ?_⟩
  dsimp [I, f]
  rw [← intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_sub intervalIntegrable_const (continuous_id'.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, integral_id]
  ring

lemma stair_dist {Q : Type} [AddCommGroup Q] [Finite Q] {p : R →+ Q}
    {g : ℕ → ℝ} {e e'} (hf : AntitoneOn f (Set.Iio n)) (hg : AntitoneOn g (Set.Iio n))
    (le : ∀ i < n, g i ≤ max (f i) 0)
    (r : (stair b n f).Rep p e) (r' : (stair b n g).Rep p e') :
    dist e.state e'.state ^ 2 = m * ∑ i ∈ Finset.range n, (max (f i) 0 - max (g i) 0)^2 := by
  let d i := max (f i) 0 - max (g i) 0
  have hd : ∀ i ∈ Finset.range n, 0 ≤ d i := fun i hi =>
    sub_nonneg.mpr (max_le (le i (Finset.mem_range.mp hi)) (le_max_right ..))
  have e₁ : ∀ t ∈ Set.Ioi (0:ℝ),
      ((stair b n f).drop t ⊔ stair b n g).len - (stair b n g).len =
        m * ∑ i ∈ Finset.range n, max (d i - t) 0 := by
    intro t ht
    have ht₀ : 0 ≤ t := le_of_lt ht
    have ha : AntitoneOn (fun i => max (f i - t) (g i)) (Set.Iio n) :=
      fun _ hi _ hj hij => max_le_max (sub_le_sub (hf hi hj hij) le_rfl) (hg hi hj hij)
    rw [h.stair_drop _ _ ht₀, h.stair_sup, h.stair_len ha, h.stair_len hg,
      ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [d]; grind
  rw [Cuts.dist_sq (h.stair_mono _ le) r r',
    setIntegral_congr_fun measurableSet_Ioi e₁, integral_const_mul,
    integral_finsetSum _ fun i hi => (triangle _ (hd i hi)).1,
    Finset.sum_congr rfl (fun i hi => (triangle _ (hd i hi)).2), ← Finset.sum_div]
  dsimp [d]; ring

lemma stair_sq (hf : AntitoneOn f (Set.Iio n)) :
    (stair b n f).sq = m * ∑ i ∈ Finset.range n, max (f i) 0 ^ 2 := by
  have r := (stair b n f).display_rep
  have h₁ := h.stair_dist hf (g := fun _ => 0) (fun _ _ _ _ _ => le_rfl)
    (fun _ _ => le_max_right ..) r (e' := .c G _ 0)
  rw [h.stair_const, h.cold _ le_rfl] at h₁
  specialize h₁ (rep_bot r.surj)
  rw [Em.state_c, anchor_zero, r.details.sq_eq] at h₁
  simpa only [max_self, sub_zero] using h₁


lemma sq (n t) : (b n t).sq = m * n * max t 0 ^ 2 := by
  rw [← h.stair_const, h.stair_sq (fun _ _ _ _ _ => le_rfl)]
  simp [mul_assoc]

lemma stair_contracts (hf : AntitoneOn f (Set.Iio n)) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (stair b n f).ContractsTo r (stair b n (fun i => r * f i)) := by
  let g i := r * f i
  have hg : AntitoneOn g (Set.Iio n) :=
    fun _ hi _ hj hij => mul_le_mul_of_nonneg_left (hf hi hj hij) hr
  have e (i) : max (g i) 0 = r * max (f i) 0 := by rw [mul_max_of_nonneg _ _ hr, mul_zero]
  have le : ∀ i < n, g i ≤ max (f i) 0 := fun i _ =>
    (le_max_left ..).trans ((e i).le.trans (mul_le_of_le_one_left (le_max_right ..) hr'))
  constructor
  intro T _ _ p hp
  have hq := hp.down (h.stair_mono _ le)
  refine ⟨hq, Eq.symm (eq_interp hr hr' (le_of_eq ?_) (le_of_eq ?_))⟩
  · refine (sq_eq_sq₀ dist_nonneg (mul_nonneg hr dist_nonneg)).mp ?_
    rw [mul_pow, dist_comm (0 : State ..), hq.rep.details.sq_eq, hp.rep.details.sq_eq,
      h.stair_sq hf, h.stair_sq hg]
    simp_rw [e, mul_pow, ← Finset.mul_sum]
    ring
  · refine (sq_eq_sq₀ dist_nonneg (mul_nonneg (sub_nonneg.mpr hr') dist_nonneg)).mp ?_
    rw [dist_comm, h.stair_dist hf hg le hp.rep hq.rep,
      mul_pow, dist_comm, hp.rep.details.sq_eq, h.stair_sq hf]
    have e' (i) : max (f i) 0 - max (g i) 0 = (1-r) * max (f i) 0 := by rw [e]; ring
    simp_rw [e', mul_pow, ← Finset.mul_sum]
    ring

lemma contracts (n t) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (b n t).ContractsTo r (b n (r*t)) := by
  rw [← h.stair_const, ← h.stair_const]
  exact h.stair_contracts (fun _ _ _ _ _ => le_rfl) hr hr'

end Cascade

/-- Critical ramp comparison: it suffices to compare a rectangle at A with
a rectangle at B at temperature proportional to 1 + the order surplus. -/
lemma Cascade.ramp_eq {a b : ℕ → ℝ → Echo G R} {m : ℝ} {n : ℕ} {t : ℝ}
    (ha : Cascade a m) (hb : Cascade b m) (ht : 0 ≤ t)
    (h : ∀ i j : ℕ, i < j → j ≤ n →
      a (i+1) (t * (j-i : ℕ)) ≤ b j (t * (j-i : ℕ))) :
    stair a n (fun i => t * (n-i : ℕ)) = stair b n (fun i => t * (n-i : ℕ)) := by
  induction n with
  | zero => simp [stair]
  | succ n ih =>
    let f (i : ℕ) := t * (n+1-i : ℕ)
    have hf : Antitone f :=
      fun _ _ e => mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le_sub_left e _) ht
    have last : f n = t := by simp [f]
    have d {c : ℕ → ℝ → Echo G R} (hc : Cascade c m) :
        (stair c (n+1) f).drop t = stair c n (fun i => t * (n-i : ℕ)) := by
      rw [hc.stair_drop _ _ ht, stair_succ, last, sub_self, hc.cold _ le_rfl, bot_sup_eq]
      unfold stair
      refine Finset.sup_congr rfl fun i hi => ?_
      have := Finset.mem_range.mp hi
      dsimp [f]
      rw [show n+1-i = n-i+1 by omega, Nat.cast_succ, mul_add, mul_one, add_sub_cancel_right]
    refine eq_of_le_len (combine ht ?_ ?_) ?_
    · have ha' : stair a (n+1) f ≤ b (n+1) (f 0) :=
        stair_le.mpr fun i hi => (h _ _ hi le_rfl).trans (hb.mono le_rfl (hf (Nat.zero_le i)))
      refine (trim_mono ht (sup_le ha' (hb.stair_upper (n+1) f
        fun i _ => hf (Nat.zero_le i)))).trans ?_
      rw [hb.trim _ _ ht]
      change b _ _ ≤ stair b _ f
      rw [stair_succ, last]
      exact le_sup_of_le_left (hb.mono le_rfl (min_le_right ..))
    · rw [d ha, d hb]
      exact (ih fun i j hij hj => h i j hij (by omega)).le
    · rw [ha.stair_len (hf.antitoneOn _), hb.stair_len (hf.antitoneOn _)]

end OAI.NumberTheory.Langlands.WeightMonodromy.Echo
