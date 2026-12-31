module

import OAI.NumberTheory.Langlands.Degree.CapacityRecovery

public import OAI.NumberTheory.Langlands.Degree.OptInterval
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Lower optimizer calculus

Integrate supporting slopes on `(0,c]`. The lower optimizer in a
restricted interval suffices; avoids integrability issues with infinite
endpoint slopes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric

open MeasureTheory Filter Topology

private theorem integral_support {f g : ℝ → ℝ} (m : Monotone g)
    (h : ∀ a b, f a + (b-a)*g a ≤ f b) {a b} (le : a ≤ b) :
    ∫ x in Set.Ioc a b, g x = f b - f a := by
  rw [← intervalIntegral.integral_of_le le]
  suffices k : ∀ (n : ℕ) {a b : ℝ}, a ≤ b →
      |(∫ x in a..b, g x) - (f b - f a)| ≤ (b-a)*(g b-g a) / 2^n by
    have l := (tendsto_const_nhds (x := (b-a)*(g b-g a))).div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto' l fun n => k n le))
  intro n
  induction n with
  | zero =>
    intro a b le
    have l : ∫ _ : ℝ in a..b, g a ≤ ∫ x in a..b, g x :=
      intervalIntegral.integral_mono_on le intervalIntegrable_const
        (m.intervalIntegrable) fun _ hx => m hx.1
    have u : ∫ x in a..b, g x ≤ ∫ _ : ℝ in a..b, g b :=
      intervalIntegral.integral_mono_on le m.intervalIntegrable
        intervalIntegrable_const fun _ hx => m hx.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at l u
    rw [pow_zero, div_one, abs_le]
    constructor <;> linarith only [l,u,h a b,h b a]
  | succ n ih =>
    intro a b le
    let t := (a+b)/2
    have l : a ≤ t := by unfold t; linarith
    have u : t ≤ b := by unfold t; linarith
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := t)
      m.intervalIntegrable m.intervalIntegrable,
      show f b - f a = (f t - f a) + (f b - f t) by ring,
      add_sub_add_comm]
    refine (abs_add_le _ _).trans ((add_le_add (ih l) (ih u)).trans (le_of_eq ?_))
    unfold t
    rw [pow_succ]
    ring

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

/-- The lower optimizing prefix in `⊥..p`. -/
abbrev cloud (D : Degree L) (p : L) (t : ℝ) := D.botOpt ⊥ p t

namespace Cloud

variable (D : Degree L) (p : L)

theorem mem (t : ℝ) : cloud D p t ∈ D.opts ⊥ p t :=
  D.botOpt_mem bot_le t

theorem le (t : ℝ) : cloud D p t ≤ p := (mem D p t).1.2

theorem reward (t : ℝ) :
    D.reward t (cloud D p t) = ↑(D.capacity p t) :=
  (mem D p t).2.trans (D.optVal_bot _ _)

omit [CutOK L] in
private theorem valid : D ⊥ ≠ ⊥ := by rw [D.bot]; simp

theorem inner (t : ℝ) (x : L) (h : x ≤ p) :
    D.reward t x ≤ D.reward t (cloud D p t) :=
  (D.mem_opts.mp (mem D p t)).2 x ⟨bot_le,h⟩

theorem mono : Monotone (cloud D p) := fun a b h => by
  rcases h.eq_or_lt with rfl|lt
  · exact le_rfl
  exact D.le_of_opts (mem D p _) (valid D) (mem D p _) le_rfl lt

theorem minimal (t : ℝ) {x : L} (le : x ≤ p)
    (h : D.reward t (cloud D p t) ≤ D.reward t x) : cloud D p t ≤ x :=
  D.botOpt_le (D.mem_opts.mpr ⟨⟨bot_le,le⟩,
    fun _ hx => (inner D p t _ hx.2).trans h⟩)

theorem nested {p q : L} (hp : p ≤ q) (t : ℝ) :
    cloud D p t ≤ cloud D q t := by
  apply le_trans _ (inf_le_right (a := cloud D p t))
  apply minimal _ _ _ (inf_le_left.trans (le D p t))
  have k := D.reward_supermod t (cloud D p t) (cloud D q t)
  have u := inner D q t _ (sup_le ((le D p t).trans hp) (le D q t))
  apply (D.reward_cancel_of_opts (mem D q t) (valid D) t).add_le_add_iff_right.mp
  refine k.trans ?_
  rw [add_comm]
  exact add_le_add_right u _

theorem mono_rk : Monotone fun t => rk (cloud D p t) :=
  fun _ _ h => rk_mono (mono D p h)

theorem from_left [MetricSpace L] [RankMetric L] {t : ℝ} {a : ℕ → ℝ}
    (hm : StrictMono a) (ht : ∀ n, a n < t) (l : Tendsto a atTop (𝓝 t)) :
    Tendsto (fun n => cloud D p (a n)) atTop (𝓝 (cloud D p t)) :=
  D.tendsto_botOpt (valid D) bot_le hm ht l (fun _ => mem D p _)

theorem exists_limit [MetricSpace L] [RankMetric L] (t : ℝ) :
    ∃ a : ℕ → ℝ, (∀ n, a n < t) ∧ Tendsto a atTop (𝓝 t) ∧
      Tendsto (fun n => cloud D p (a n)) atTop (𝓝 (cloud D p t)) := by
  obtain ⟨a,hm,ht,l⟩ := exists_seq_strictMono_tendsto t
  exact ⟨a,ht,l,from_left D p hm ht l⟩

theorem integral_rk {a b : ℝ} (h : a ≤ b) :
    ∫ t in Set.Ioc a b, rk (cloud D p t) =
      D.capacity p b - D.capacity p a := by
  refine integral_support (mono_rk D p) (f := D.capacity p) ?_ h
  intro x y
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, ← reward, ← Degree.reward_shift]
  exact D.reward_le_capacity _ (le D p _)

theorem anti_gap (x : L) : Antitone fun t => gap x (cloud D p t) :=
  fun _ _ h => gap_anti_right (mono D p h) x

theorem cost_le {t : ℝ} (ht : 0 ≤ t) : -D (cloud D p t) ≤ -D p := by
  rw [EReal.neg_le_neg_iff]
  have k := inner D p t p le_rfl
  unfold Degree.reward at k
  refine (EReal.addLECancellable_coe _).add_le_add_iff_right.mp
    (k.trans (add_le_add_right ?_ _))
  exact EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left (rk_mono (le D p _)) ht)

theorem self_gap (t : ℝ) :
    gap p (cloud D p t) = rk p - rk (cloud D p t) := by
  rw [gap, inf_eq_right.mpr (le D p t)]

/-- Across positive regime, cost dominates integral of deficits. -/
theorem integral_gap (np : ∀ x, D x ≤ 0) {c : ℝ} (hc : 0 ≤ c)
    {x : L} (hx : x ≤ p) :
    (↑(∫ t in Set.Ioc 0 c, gap x (cloud D p t)) : EReal) ≤ -D x := by
  have z : D.capacity x 0 = 0 := by
    refine le_antisymm (D.capacity_le ?_) (D.capacity_nonneg ..)
    intro y _
    simpa only [Degree.reward, zero_mul, EReal.coe_zero, add_zero] using np y
  have k : (∫ t in Set.Ioc 0 c, gap x (cloud D p t)) ≤
      ∫ t in Set.Ioc 0 c, gap x (cloud D x t) :=
    setIntegral_mono_on (anti_gap D p x).intervalIntegrable.1 (anti_gap D x x).intervalIntegrable.1
      measurableSet_Ioc fun t _ => gap_anti_right (nested D hx t) x
  simp_rw [self_gap] at k
  have g := integral_rk D x hc
  rw [← intervalIntegral.integral_of_le hc, z, sub_zero] at g
  nth_rw 2 [← intervalIntegral.integral_of_le hc] at k
  rw [intervalIntegral.integral_sub intervalIntegrable_const (mono_rk D x).intervalIntegrable,
    g, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at k
  refine (EReal.coe_le_coe_iff.mpr k).trans ?_
  rw [← EReal.neg_le_neg_iff, neg_neg, ← EReal.coe_neg, neg_sub]
  exact D.le_capacity_sub x c

/-- Functoriality along a Galois pair with the net-income exchange law. -/
theorem map_le
    {M : Type*} [CompleteLattice M] [Ranked M] [CutOK M] (E : Degree M)
    (t : ℝ) {f : L → M} {g : M → L} (gc : GaloisConnection f g)
    (exchange : ∀ x y, D.reward t x + E.reward t y ≤
      E.reward t (f x ⊔ y) + D.reward t (x ⊓ g y))
    {q : M} (h : f p ≤ q) :
    f (cloud D p t) ≤ cloud E q t := by
  let x := cloud D p t
  let y := cloud E q t
  change f x ≤ y
  rw [gc]
  apply le_trans _ (inf_le_right (a := x))
  apply minimal D p t (inf_le_left.trans (le D p t))
  have k := inner E q t (f x ⊔ y)
    (sup_le ((gc.monotone_l (le D p t)).trans h) (le E q t))
  apply (E.reward_cancel_of_opts (mem E q t) (valid E) t).add_le_add_iff_right.mp
  refine (exchange x y).trans ?_
  rw [add_comm]
  exact add_le_add_right k _

end Cloud
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric
