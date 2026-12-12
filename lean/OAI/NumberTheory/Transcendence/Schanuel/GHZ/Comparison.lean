module

public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic
public import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Module

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.Apartment

open CAT
open scoped unitInterval

variable {X : Type*} [MetricSpace X] [Space X]

variable {A B : Type*} [AddCommGroup A] [Module ℝ A]
  [AddCommGroup B] [Module ℝ B]

def blend (a b : A) (t : I) : A :=
  (1 - (t:ℝ)) • a + (t:ℝ) • b

@[simp] lemma blend_fst (x y : A × B) (t : I) :
    (blend x y t).1 = blend x.1 y.1 t := rfl

@[simp] lemma blend_snd (x y : A × B) (t : I) :
    (blend x y t).2 = blend x.2 y.2 t := rfl

@[simp] lemma blend_pair (x₁ x₂ : A) (y₁ y₂ : B) (t : I) :
    blend (x₁, y₁) (x₂, y₂) t = (blend x₁ x₂ t, blend y₁ y₂ t) := rfl

@[simp] lemma blend_same (a : A) (t : I) :
    blend a a t = a := by
  unfold blend; module

lemma blend_rev (a b : A) (t : I) :
    blend b a (σ t) = blend a b t := by
  rw [blend, blend, unitInterval.coe_symm_eq]
  module

def mirror (a b : A) : A := b + (b-a)

lemma blend_mirror (a b : A) :
    blend a (mirror a b) halfTime = b := by
  rw [blend, mirror, coe_halfTime]
  module

/-- A squared distance model satisfying Euclidean comparison equality.
We don't need positivity here. -/
structure Form (A : Type*) [AddCommGroup A] [Module ℝ A] where
  d : A → A → ℝ
  symm (x y : A) : d x y = d y x
  self (x : A) : d x x = 0
  chord (a b : A) (t : I) (x : A) : d x (blend a b t) =
    (1-t) * d x a + t * d x b - (1-t) * (t:ℝ) * d a b

def Form.line (s : ℝ) : Form ℝ where
  d x y := s * (x-y)^2
  symm _ _ := by ring
  self _ := by ring
  chord _ _ _ _ := by simp only [blend, smul_eq_mul]; ring

def Form.add (q : Form A) (r : Form B) : Form (A × B) where
  d x y := q.d x.1 y.1 + r.d x.2 y.2
  symm _ _ := by rw [q.symm, r.symm]
  self _ := by rw [q.self, r.self, add_zero]
  chord _ _ _ _ := by
    rw [blend_fst, blend_snd, q.chord, r.chord]
    ring

lemma Form.left (q : Form A) (a b : A) (t : I) :
    q.d a (blend a b t) = (t:ℝ)^2 * q.d a b := by
  rw [q.chord, q.self]; ring

lemma Form.right (q : Form A) (a b : A) (t : I) :
    q.d b (blend a b t) = (1-t)^2 * q.d a b := by
  rw [q.chord, q.self, q.symm b a]; ring

variable {S : Set A} {q : Form A} {f : A → X} {a b : A}

/-- The map contracts relative to the cost. -/
def Cheap (S : Set A) (q : Form A) (f : A → X) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → dist (f x) (f y) ^ 2 ≤ q.d x y

def Exact (q : Form A) (f : A → X) (x y : A) : Prop :=
  dist (f x) (f y) ^ 2 = q.d x y

omit [Space X] in
lemma Exact.symm (h : Exact q f a b) : Exact q f b a := by
  rw [Exact, dist_comm, q.symm]; exact h

lemma Cheap.chord (h : Cheap S q f) (ha : a ∈ S) (hb : b ∈ S)
    (e : Exact q f a b) (t : I) (ht : blend a b t ∈ S) :
    f (blend a b t) = chord (f a) (f b) t := by
  apply eq_chord
  · apply le_of_sq_le_sq _ (mul_nonneg t.2.1 dist_nonneg)
    rw [mul_pow, e, ← q.left, dist_comm]
    exact h ha ht
  · apply le_of_sq_le_sq _ (mul_nonneg (sub_nonneg.mpr t.2.2) dist_nonneg)
    rw [mul_pow, e, ← q.right, dist_comm]
    exact h hb ht

/-- One end; reverse the segment to get the other as well. -/
lemma Cheap.back (h : Cheap S q f) (ha : a ∈ S) (hb : b ∈ S)
    (e : Exact q f a b) {z : A} (hz : z ∈ S)
    (t : I) (h1 : (t:ℝ) < 1)
    (ht : blend a b t ∈ S)
    (hm : Exact q f z (blend a b t)) :
    Exact q f z a := by
  have g := cn (f a) (f b) t (f z)
  rw [← h.chord ha hb e t ht, e, hm, q.chord] at g
  refine le_antisymm (h hz ha) ?_
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h1)
  linarith only [g, mul_le_mul_of_nonneg_left (h hz hb) t.2.1]

lemma axes {r : Form B} {f : A × B → X}
    (h : Cheap Set.univ (q.add r) f)
    (hA : ∀ a b c, dist (f (a,c)) (f (b,c)) ^ 2 = q.d a b)
    (hB : ∀ a c d, dist (f (a,c)) (f (a,d)) ^ 2 = r.d c d)
    (x y : A × B) :
    Exact (q.add r) f x y := by
  rcases x with ⟨a,c⟩
  rcases y with ⟨b,d⟩
  refine h.back trivial (b := (mirror b a, d)) trivial ?_
    trivial halfTime (by rw [coe_halfTime]; norm_num) trivial ?_
  · simp [Exact, Form.add, hA, r.self]
  · simp [Exact, Form.add, blend_mirror, hB, q.self]

/-! ## Wall argument -/

section Wall

variable {side : A → ℝ}

structure Chambers (S : Set A) (q : Form A) (f : A → X) (side : A → ℝ) : Prop where
  west ⦃x y : A⦄ : x ∈ S → y ∈ S → side x ≤ 0 → side y ≤ 0 → Exact q f x y
  east ⦃x y : A⦄ : x ∈ S → y ∈ S → 0 ≤ side x → 0 ≤ side y → Exact q f x y
  cut ⦃x y : A⦄ : x ∈ S → y ∈ S → side x < 0 → 0 < side y →
    ∃ t : I, 0 < (t:ℝ) ∧ (t:ℝ) < 1 ∧ blend x y t ∈ S ∧ side (blend x y t) = 0

omit [Space X] in
lemma Chambers.complete (c : Chambers S q f side)
    (h : ∀ a b, a ∈ S → b ∈ S → side a < 0 → 0 < side b → Exact q f a b)
    (ha : a ∈ S) (hb : b ∈ S) :
    Exact q f a b := by
  by_cases w : side a ≤ 0 ∧ side b ≤ 0
  · exact c.west ha hb w.1 w.2
  by_cases e : 0 ≤ side a ∧ 0 ≤ side b
  · exact c.east ha hb e.1 e.2
  rcases not_and_or.mp w with lt|lt
  · have la := lt_of_not_ge lt
    exact (h _ _ hb ha (lt_of_not_ge fun hb => e ⟨la.le, hb⟩) la).symm
  · have lb := lt_of_not_ge lt
    exact h _ _ ha hb (lt_of_not_ge fun ha => e ⟨ha, lb.le⟩) lb

/-- Cold case: straightness extends chamber metrics across the wall. -/
lemma Chambers.straight (c : Chambers S q f side)
    (h : ∀ a b, a ∈ S → b ∈ S → side a < 0 → 0 < side b →
      ∀ t : I, f (blend a b t) = chord (f a) (f b) t)
    (ha : a ∈ S) (hb : b ∈ S) :
    Exact q f a b := by
  refine c.complete ?_ ha hb
  intro x y hx hy lx ly
  obtain ⟨t, h0, -, ht, w⟩ := c.cut hx hy lx ly
  have e := c.west hx ht lx.le w.le
  rw [Exact, h x y hx hy lx ly t, dist_comm, dist_chord_left,
      mul_pow, q.left] at e
  exact mul_left_cancel₀ (pow_ne_zero 2 h0.ne') e

/-- Warm case: contraction, chamber metrics and one transverse test. -/
lemma Chambers.propagate (c : Chambers S q f side)
    (h : Cheap S q f) {w e : A} (hw : w ∈ S) (he : e ∈ S)
    (lw : side w < 0) (le : 0 < side e) (test : Exact q f w e)
    (ha : a ∈ S) (hb : b ∈ S) :
    Exact q f a b := by
  refine c.complete ?_ ha hb
  intro x y hx hy lx ly
  have hwy : Exact q f y w := by
    obtain ⟨t, -, h1, ht, eq⟩ := c.cut hw he lw le
    exact h.back hw he test hy t h1 ht (c.east hy ht ly.le eq.ge)
  obtain ⟨t, h0, -, ht, eq⟩ := c.cut hw hy lw ly
  rw [← blend_rev w y] at ht eq
  exact h.back hy hw hwy hx (σ t) (by rw [unitInterval.coe_symm_eq]; linarith)
    ht (c.west hx ht lx.le eq.le)

lemma secant {x y : ℝ} (hx : x < 0) (hy : 0 < y) :
    ∃ t : I, 0 < (t:ℝ) ∧ (t:ℝ) < 1 ∧ blend x y t = 0 := by
  have ha : 0 < y-x := by linarith
  have h0 : 0 < -x/(y-x) := div_pos (neg_pos.mpr hx) ha
  have h1 : -x/(y-x) < 1 := (div_lt_one ha).mpr (by linarith)
  refine ⟨⟨_, h0.le, h1.le⟩, h0, h1, ?_⟩
  change (1- -x/(y-x)) * x + -x/(y-x) * y = 0
  linear_combination div_mul_cancel₀ (-x) ha.ne'

end Wall

/-! ## Straightness -/

def Straight (f : A → X) : Prop :=
  ∀ (a b : A) (t : I), f (blend a b t) = chord (f a) (f b) t

lemma straight_of_exact (h : ∀ a b, Exact q f a b) :
    Straight f :=
  fun a b t => (show Cheap Set.univ q f from fun _ _ _ _ => le_of_eq (h ..)).chord
    trivial trivial (h a b) t trivial

private lemma Straight.step_le (h : Straight f) (x y a b : A)
    (e : y - x = b - a) : dist (f x) (f y) ≤ dist (f a) (f b) := by
  let c := mirror a b
  let d := mirror a x
  have hac : blend a c halfTime = b := blend_mirror ..
  have hda : blend d a halfTime = x := by
    simpa only [symm_halfTime] using (blend_rev a d halfTime).trans (blend_mirror ..)
  have hdc : blend d c halfTime = y := by
    calc
      _ = x + (b-a) := by dsimp [blend, d, c, mirror]; module
      _ = y := by rw [← e]; abel
  rw [← hda, ← hdc, h, h]
  apply (dist_chord_tip ..).trans
  apply le_of_eq
  calc
    _ = dist (chord (f a) (f c) halfTime) (f a) := (dist_chord_left ..).symm
    _ = dist (f a) (f b) := by rw [← h, hac, dist_comm]

lemma Straight.step (h : Straight f) (x y a b : A)
    (e : y - x = b - a) : dist (f x) (f y) = dist (f a) (f b) :=
  le_antisymm (h.step_le _ _ _ _ e) (h.step_le _ _ _ _ e.symm)

variable {Y : Type*} [MetricSpace Y] [Space Y]

lemma Straight.congr (h : Straight f) {g : A → Y}
    (d : ∀ a b, dist (g a) (g b) = dist (f a) (f b)) :
    Straight g := by
  intro a b t
  apply eq_chord
  · rw [d, h, d, dist_chord_left]
  · rw [d, h, d, dist_chord_right]

private lemma product_le (h : Straight f) {p : A × A → Y}
    (L : ∀ a b c, dist (p (a,c)) (p (b,c)) = dist (f a) (f b))
    (R : ∀ a b c, dist (p (a,b)) (p (a,c)) = dist (f b) (f c))
    (x y : A × A) (t : I) :
    dist (p (blend x y t)) (p x) ≤ t * dist (p x) (p y) := by
  have l a b c := h.congr (g := fun x => p (x,c)) (fun _ _ => L ..) a b t
  have r a b c := h.congr (g := fun x => p (a,x)) (fun _ _ => R ..) b c t
  dsimp only at l r
  rcases x with ⟨a,c⟩
  rcases y with ⟨b,d⟩
  rw [blend_pair, l, dist_comm]
  refine le_of_sq_le_sq ((cn ..).trans ?_) (mul_nonneg t.2.1 dist_nonneg)
  rw [R, L, dist_comm (f c), h, dist_chord_left, r]
  have g := cn (p (b,c)) (p (b,d)) t (p (a,c))
  rw [L, R] at g
  have ht : 0 ≤ (t:ℝ) := t.2.1
  linear_combination (t:ℝ) * g

lemma Straight.product (h : Straight f) {p : A × A → Y}
    (L : ∀ a b c, dist (p (a,c)) (p (b,c)) = dist (f a) (f b))
    (R : ∀ a b c, dist (p (a,b)) (p (a,c)) = dist (f b) (f c)) :
    Straight p := by
  intro x y t
  refine eq_chord (product_le h L R x y t) ?_
  rw [dist_comm (p x)]
  simpa only [blend_rev, unitInterval.coe_symm_eq] using product_le h L R y x (σ t)

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.Apartment
