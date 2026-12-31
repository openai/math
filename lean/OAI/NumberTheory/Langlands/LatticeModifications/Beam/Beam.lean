module

public import OAI.NumberTheory.Langlands.LatticeModifications.Convex
import OAI.NumberTheory.Langlands.PressureBook
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Tactic.Linarith

/-!
# Two rays jointly dominate the chord

Coherent price families in a positive window. Chord inequality from
balance switches only; implies joint convexity of lengths even in
quotienting out by a fixed offer. Direct proof by sliding accumulated
rank from ray to ray at the indicated rate. Paper 4 §38.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Set
open scoped Topology

variable {α : Type*} [Lattice α] [Ranked α] [Lowers α] [OrderBot α]

structure Beam (α : Type*) [Lattice α] [Ranked α] [Lowers α] [OrderBot α] where
  get : ℝ → α
  empty : ∃ t, get t = ⊥
  lowers (t) {s} : 0 ≤ s → lower s (get t) = get (t-s)

namespace Beam

instance : CoeFun (Beam α) (fun _ => ℝ → α) := ⟨get⟩

variable (x y : Beam α)

theorem path : IsOfferPath x univ :=
  ⟨fun _ _ _ _ => trivial, fun t _ _ => x.lowers t⟩

lemma mono : Monotone x :=
  fun _ _ => x.path.le (mem_univ _)

lemma continuous_gap (w : α) : Continuous (fun t => gap (x t) w) :=
  continuousOn_univ.mp ((x.path.convexOn_gap _).continuousOn isOpen_univ)

variable {a b : ℝ}

/-- A one-sided length switch. -/
lemma switch (z w : α) (ha : 0 < a) (hb : 0 < b)
    (h : ∀ t, 0 ≤ t → z ≤ y (-a*t) ⊔ (x (b*t) ⊔ w)) :
    a * gap z (x 0 ⊔ w) ≤ b * gap (y 0) (z ⊔ w) := by
  have ht : Tendsto (fun d => b * gap (y (a*d)) (z ⊔ w)) (𝓝[>] 0) (𝓝 (b * gap (y 0) (z ⊔ w))) := by
    apply tendsto_const_nhds.mul
    refine ((y.continuous_gap (z ⊔ w)).tendsto 0).comp (f := fun d => a*d) ?_
    simpa using (tendsto_const_nhds (x := a)).mul
      (show Tendsto (fun d => d) (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
  let A t := gap z (x (b*t) ⊔ w)
  let B t := gap (y (-a*t + a*d)) (z ⊔ w)
  have step (t : ℝ) (ht : 0 ≤ t) :
      a * (A t - A (t+d)) ≤ b * (B t - B (t+d)) := by
    have ad := mul_pos ha hd
    have bd := mul_pos hb hd
    let Y := y (-a*t + a*d)
    let X := x (b*t) ⊔ w
    have e : lower (a*d) Y = y (-a*t) := by rw [y.lowers _ ad.le, add_sub_cancel_right]
    have hA : A t - A (t+d) ≤ clip (lower (a*d) Y) X (b*d) := by
      rw [e, ← clip_sup_self]
      apply le_trans _ (clip_mono_left (h t ht) _ _)
      apply sub_le_sub le_rfl
      apply le_trans _ (gap_lower_le (b*d) z _)
      apply gap_anti_right
      rw [lower_sup, x.lowers _ bd.le, mul_add, add_sub_cancel_right]
      exact sup_le_sup le_rfl (lower_le ..)
    have hB : clip Y X (a*d) ≤ B t - B (t+d) := by
      unfold B
      have : -a*(t+d)+a*d = -a*t := by ring
      rw [this, ← e]
      change _ ≤ clip Y (z ⊔ w) (a*d)
      rw [clip_eq_gap, clip_eq_gap]
      apply gap_anti_right
      rw [e]
      exact sup_le le_sup_left (sup_le (h t ht)
        (le_trans (show w ≤ X from le_sup_right) le_sup_right))
    calc
      _ ≤ a * ((b*d) * (clip Y X (a*d) / (a*d))) :=
        mul_le_mul_of_nonneg_left (hA.trans (TailLE_of_lower Y X ad _ bd)) ha.le
      _ = b * clip Y X (a*d) := by
        rw [← mul_assoc, mul_left_comm a b d, mul_assoc, mul_div_cancel₀ _ ad.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hB hb.le
  have sum (n : ℕ) : a * (A 0 - A (n*d)) ≤ b * (B 0 - B (n*d)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      simpa only [Nat.cast_succ, add_mul, one_mul, ← mul_add, sub_add_sub_cancel]
        using add_le_add ih (step (n*d) (mul_nonneg (Nat.cast_nonneg _) hd.le))
  obtain ⟨s, hs⟩ := y.empty
  obtain ⟨n, hn⟩ := exists_nat_gt (-s / (a*d))
  have hnd : -a * ((n:ℝ)*d) ≤ s := by
    rw [neg_mul, neg_le, mul_left_comm]
    exact ((div_lt_iff₀ (mul_pos ha hd)).mp hn).le
  have hA : A (n*d) = 0 := gap_eq_zero.mpr (le_trans
    (h _ (mul_nonneg (Nat.cast_nonneg _) hd.le))
    (sup_le (((y.mono hnd).trans_eq hs).trans bot_le) le_rfl))
  have h0 := sum n
  rw [hA, sub_zero] at h0
  simpa only [A, B, mul_zero, zero_add] using h0.trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (gap_nonneg ..)) hb.le)

/-- Two priced beams jointly dominate. -/
lemma chord (z w : α) (ha : 0 < a) (hb : 0 < b)
    (h : ∀ t, z ≤ x (b*t) ⊔ y (-a*t) ⊔ w) :
    (a+b) * gap z w ≤ a * gap (x 0) w + b * gap (y 0) w := by
  have h₁ := x.switch y z w ha hb fun t _ => by rw [← sup_assoc, sup_comm (y _)]; exact h t
  have h₂ := y.switch x z w hb ha fun t _ => by
    simpa only [neg_mul, mul_neg, neg_neg, sup_assoc] using h (-t)
  have id (x : α) : gap z (x ⊔ w) = gap z w + gap x (z ⊔ w) - gap x w := by
    simp only [gap_eq, ← sup_assoc]
    rw [sup_comm x z]
    ring
  rw [id] at h₁ h₂
  linarith

def fee (p : ℝ) : Beam α where
  get t := x (p+t)
  empty := by
    obtain ⟨s, hs⟩ := x.empty
    exact ⟨s-p, by simpa using hs⟩
  lowers t _ hs := by rw [x.lowers _ hs, add_sub_assoc]

/-- Superpose two beams at respective offsets (via `fee`). -/
def join : Beam α where
  get t := x t ⊔ y t
  empty := by
    obtain ⟨s, hs⟩ := x.empty
    obtain ⟨t, ht⟩ := y.empty
    exact ⟨min s t, le_bot_iff.mp (sup_le ((x.mono (min_le_left ..)).trans_eq hs)
      ((y.mono (min_le_right ..)).trans_eq ht))⟩
  lowers t _ hs := by rw [lower_sup, x.lowers _ hs, y.lowers _ hs]

@[simp] lemma fee_get (p t : ℝ) : x.fee p t = x (p+t) := rfl
@[simp] lemma join_get (t : ℝ) : x.join y t = x t ⊔ y t := rfl

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Beam pencil with the chord property. -/
structure Bends (s : Set E) (f : E → Beam α) : Prop where
  convex : Convex ℝ s
  span : ∀ {x}, x ∈ s → ∀ {y}, y ∈ s → ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
    a + b = 1 → ∀ p q, f (a • x + b • y) (a*p+b*q) ≤ f x p ⊔ f y q

namespace Bends

variable {s : Set E} {f g : E → Beam α}

lemma const (hs : Convex ℝ s) : Bends s (fun _ => x) := by
  refine ⟨hs, ?_⟩
  intro _ _ _ _ a b ha hb h p q
  rcases le_total p q with e|e
  · exact (x.mono (le_trans (add_le_add (mul_le_mul_of_nonneg_left e ha) le_rfl)
      (by rw [← add_mul, h, one_mul]))).trans le_sup_right
  · exact (x.mono (le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left e hb))
      (by rw [← add_mul, h, one_mul]))).trans le_sup_left

lemma join (hf : Bends s f) (hg : Bends s g) : Bends s (fun x => (f x).join (g x)) := by
  refine ⟨hf.convex, ?_⟩
  intro x hx y hy a b ha hb h p q
  simp only [join_get]
  rw [sup_sup_sup_comm]
  exact sup_le_sup (hf.span hx hy ha hb h p q) (hg.span hx hy ha hb h p q)

lemma fee (hf : Bends s f) {p : E → ℝ} (hp : ConvexOn ℝ s p) :
    Bends s (fun x => (f x).fee (p x)) := by
  refine ⟨hf.convex, ?_⟩
  intro x hx y hy a b ha hb h r t
  simp only [fee_get]
  apply le_trans ((f _).mono _) (hf.span hx hy ha hb h _ _)
  rw [mul_add, mul_add, add_add_add_comm]
  exact add_le_add (hp.2 hx hy ha hb h) le_rfl

lemma convexOn_gap (hf : Bends s f) (p : ℝ) (w : α) :
    ConvexOn ℝ s (fun x => gap (f x p) w) := by
  refine convexOn_iff_forall_pos.mpr ⟨hf.convex, ?_⟩
  intro x hx y hy a b ha hb h
  have H := ((f x).fee p).chord ((f y).fee p) (f (a • x + b • y) p) w ha hb (by
    intro t
    have h' := hf.span hx hy ha.le hb.le h (p+b*t) (p+ -a*t)
    rw [show a * (p+b*t)+b*(p+ -a*t) = (a+b)*p by ring, h, one_mul] at h'
    exact h'.trans le_sup_left)
  simpa only [h, one_mul, fee_get, add_zero, smul_eq_mul] using H

lemma convexOn_fee (hf : Bends s f) {p : E → ℝ} (hp : ConvexOn ℝ s p) (w : α) :
    ConvexOn ℝ s (fun x => gap (f x (p x)) w) := by
  simpa using (hf.fee hp).convexOn_gap 0 w

end Bends

end Beam

end OAI.NumberTheory.Langlands.LatticeModifications

