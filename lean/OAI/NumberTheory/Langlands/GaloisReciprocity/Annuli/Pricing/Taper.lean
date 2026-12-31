module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Pricing.Grid

/-!
# Turned contour geometry: taper, collars, and nodes
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Pricing

abbrev Shade := Fin 3

def sign (c : Shade) : ℝ := (c.val:ℝ) - 1

@[simp] lemma sign_cold : sign 0 = -1 := by norm_num [sign]
@[simp] lemma sign_gray : sign 1 = 0 := by norm_num [sign]
@[simp] lemma sign_hot : sign 2 = 1 := by norm_num [sign]

lemma sign_abs (c) : |sign c| ≤ 1 := by fin_cases c <;> norm_num [sign]

lemma sign_mono : Monotone sign := fun _ _ h =>
  sub_le_sub (Nat.cast_le.mpr h) le_rfl

open Sweep

/-- A small positive rational. -/
structure Apron where
  γ : ℝ
  rat : RatDepth γ
  pos : 0 < γ
  lt : γ < 1

def Apron.lo (a : Apron) (s : ℝ) := s * (1 - a.γ)
def Apron.hi (a : Apron) (s : ℝ) := s * (1 + a.γ)

structure Taper extends Apron where
  D : ℝ
  large : 1 ≤ D
  ratD : RatDepth D

namespace Taper

variable (t : Taper) (n : ℕ)

lemma dp : 0 < t.D := zero_lt_one.trans_le t.large

def amp (x : ℝ) := min t.D (t.γ * max 0 (min x (n - x)))

def shape (c : Shade) (x : ℝ) := n - x + sign c * t.amp n x

lemma amp_nonneg (x) : 0 ≤ t.amp n x := le_min t.dp.le (mul_nonneg t.pos.le (le_max_left ..))
lemma amp_le (x) : t.amp n x ≤ t.D := min_le_left ..

lemma outer (c) {x : ℝ} (h : x ≤ 0 ∨ n ≤ x) : t.shape n c x = n - x := by
  have e : min x (n - x) ≤ 0 := min_le_iff.mpr (h.imp_right sub_nonpos.mpr)
  simp [shape, amp, e, t.dp.le]

lemma rational (c) {x} (h : RatDepth x) : RatDepth (t.shape n c x) := by
  refine RatDepth.add ((RatDepth.natCast _).sub h) (RatDepth.mul
    ((RatDepth.natCast _).sub RatDepth.one) ?_)
  rw [amp, min_def]
  split
  · exact t.ratD
  apply RatDepth.mul t.rat
  rw [max_def, min_def]
  split_ifs
  · exact h
  · exact .zero
  · exact (RatDepth.natCast _).sub h
  · exact .zero

lemma mono (x) {c d} (h : c ≤ d) : t.shape n c x ≤ t.shape n d x :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_right (sign_mono h) (t.amp_nonneg n x))

lemma error (c x) : |t.shape n c x - (n - x)| ≤ t.D := by
  rw [shape, add_sub_cancel_left, abs_mul, abs_of_nonneg (t.amp_nonneg n x)]
  exact (mul_le_of_le_one_left (t.amp_nonneg ..) (sign_abs c)).trans (t.amp_le ..)

def band := ⌈t.D / t.γ⌉₊

lemma full {x : ℝ} (hx : t.band ≤ x) (hy : x + t.band ≤ n) : t.amp n x = t.D :=
  min_eq_left ((div_le_iff₀' t.pos).mp ((Nat.le_ceil _).trans (le_max_of_le_right (le_min hx (le_sub_iff_add_le'.mpr hy)))))

lemma continuous_shape (c) : Continuous (t.shape n c) := by unfold shape amp; fun_prop

lemma drop {x y} (h : x ≤ y) (c) :
    t.shape n c x - t.shape n c y ∈ Set.Icc ((y - x) * (1 - t.γ)) ((y - x) * (1 + t.γ)) := by
  have hx := sub_nonneg.mpr h
  have b : |t.amp n y - t.amp n x| ≤ t.γ * (y - x) := by
    refine (abs_min_sub_min_le_max ..).trans (max_le (by simpa using mul_nonneg t.pos.le hx) ?_)
    rw [←mul_sub, abs_mul, abs_of_pos t.pos]
    refine mul_le_mul_of_nonneg_left ((abs_max_sub_max_le_max ..).trans
      (max_le (by simpa using hx) ((abs_min_sub_min_le_max ..).trans ?_))) t.pos.le
    rw [sub_sub_sub_cancel_left, abs_sub_comm x, abs_of_nonneg hx, max_self]
  have e : |sign c * (t.amp n y - t.amp n x)| ≤ t.γ * (y - x) := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sign_abs c)).trans b
  unfold shape
  constructor <;> linarith [(abs_le.mp e).1, (abs_le.mp e).2]

lemma strictAnti (c) : StrictAnti (t.shape n c) := fun _ _ h =>
  sub_pos.mp ((mul_pos (sub_pos.mpr h) (sub_pos.mpr t.lt)).trans_le (t.drop n h.le c).1)

variable {s : ℝ}

lemma drop_scaled (hs : 0 ≤ s) {x y} (h : x ≤ y) (c) :
    s * t.shape n c x - s * t.shape n c y ∈ Set.Icc ((y - x) * t.lo s) ((y - x) * t.hi s) := by
  unfold Apron.lo Apron.hi
  rw [←mul_sub, mul_left_comm _ s, mul_left_comm (y - x) s]
  exact ⟨mul_le_mul_of_nonneg_left (t.drop n h c).1 hs, mul_le_mul_of_nonneg_left (t.drop n h c).2 hs⟩

/-- Ordering across a step and in reverse after shifting through the full window. -/
lemma through {r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (h : t.hi s ≤ t.lo r)
    {x : ℝ} (hx : x ∈ Set.Icc 0 (n:ℝ)) (c d) :
    r * t.shape n d x - s * t.shape n c x ∈ Set.Icc 0 ((r - s) * n) := by
  constructor
  swap
  · have a := (t.drop_scaled n hs hx.1 c).2.trans ((mul_le_mul_of_nonneg_left h
      (sub_nonneg.mpr hx.1)).trans (t.drop_scaled n hr hx.1 d).1)
    rw [t.outer n c (.inl le_rfl), t.outer n d (.inl le_rfl)] at a
    linarith
  · have a := (t.drop_scaled n hs hx.2 c).2.trans ((mul_le_mul_of_nonneg_left h
      (sub_nonneg.mpr hx.2)).trans (t.drop_scaled n hr hx.2 d).1)
    rw [t.outer n c (.inr le_rfl), t.outer n d (.inr le_rfl)] at a
    linarith

lemma shape_fin (c) (j : Fin n) : t.shape n c j ∈ Set.Icc 0 (n:ℝ) := by
  refine ⟨?_, ?_⟩
  · simpa [t.outer n c (.inr le_rfl)] using
      (t.strictAnti n c).antitone (show (j.val:ℝ) ≤ n by exact_mod_cast j.isLt.le)
  · simpa [t.outer n c (.inl le_rfl)] using
      (t.strictAnti n c).antitone (show (0:ℝ) ≤ j.val by positivity)

lemma surj (c) : Function.Surjective (t.shape n c) := by
  intro x
  let a := min 0 ((n:ℝ) - x)
  let b := max (n:ℝ) (n - x)
  have hab : a ≤ b := (min_le_right ..).trans (le_max_right ..)
  refine (intermediate_value_Icc' hab (t.continuous_shape n c).continuousOn
    (show x ∈ _ from ?_)).imp (fun _ h => h.2)
  rw [t.outer n c (.inr (le_max_left ..)), t.outer n c (.inl (min_le_left ..))]
  exact ⟨sub_le_comm.mp (le_max_right ..), le_sub_comm.mp (min_le_right ..)⟩

/-- Grade radii at a crossing. -/
structure Levels (s r v : ℝ) (f : Shade → ℝ) : Prop where
  mono : Monotone f
  close : ∀ c, |f c - f 1| ≤ t.D
  lower : ∀ c (j : ℤ), f c ≤ j + max (s * t.shape n c j + v) (r * t.shape n c j)
  upper : ∀ c, ∃ j : ℤ, (j:ℝ) + max (s * t.shape n c j + v) (r * t.shape n c j) ≤ f c + 1

lemma levels {r : ℝ} (hs : 0 ≤ s) (h : s < r)
    (l : t.hi s ≤ 1) (u : 1 ≤ t.lo r) (v) :
    ∃ f, t.Levels n s r v f := by
  let a := v / (r - s)
  have hr := hs.trans h.le
  have ae : s * a + v = r * a := by
    have e : a * (r - s) = v := div_mul_cancel₀ _ (sub_pos.mpr h).ne'
    linarith
  choose x hx using fun c => t.surj n c a
  refine ⟨fun c => x c + r * a, ?_, ?_, ?_, ?_⟩
  · intro c d cd
    apply add_le_add_left
    apply (t.strictAnti n c).le_iff_ge.mp
    rw [hx, ←hx d]
    exact t.mono n _ cd
  · intro c
    rw [add_sub_add_right_eq_sub]
    have k := hx 1
    simp [shape] at k
    convert t.error n c (x c) using 2
    rw [hx, ←k]
    ring
  · intro c j
    rw [add_max]
    rcases le_total (x c) (j:ℝ) with k | k
    · have e := (t.drop_scaled n hs k c).2.trans
        (mul_le_of_le_one_right (sub_nonneg.mpr k) l)
      rw [hx] at e
      exact le_max_of_le_left (by linarith)
    · have e := (le_mul_of_one_le_right (sub_nonneg.mpr k) u).trans
        (t.drop_scaled n hr k c).1
      rw [hx] at e
      exact le_max_of_le_right (by linarith)
  · intro c
    have k := (t.strictAnti n c).antitone (Int.le_ceil (x c))
    rw [hx] at k
    exact ⟨⌈x c⌉, (add_le_add (Int.ceil_lt_add_one (x c)).le
      (max_le ((add_le_add (mul_le_mul_of_nonneg_left k hs) le_rfl).trans_eq ae)
        (mul_le_mul_of_nonneg_left k hr))).trans_eq (by ring)⟩

end Taper

lemma Apron.bounds (a : Apron) {s : ℝ} (hs : 0 < s) : 0 < a.lo s ∧ a.lo s ≤ s ∧ s ≤ a.hi s :=
  ⟨mul_pos hs (by linarith [a.lt]), mul_le_of_le_one_right hs.le (by linarith [a.pos]),
    le_mul_of_one_le_right hs.le (by linarith [a.pos])⟩

namespace Grid

variable {p : ℕ} (g : Grid p)

def Clear (a : Apron) : Prop :=
  (∀ i d, 1 / (p:ℝ) < a.lo (g.angle i d) ∧ a.hi (g.angle i d) < p) ∧
  (∀ i, a.hi (g.angle i g.start) < 1) ∧
  (∀ i d, d ≠ g.start → 1 < a.lo (g.angle i d)) ∧
  ∀ i d e, d < e → a.hi (g.angle i d) < a.lo (g.angle i e)

lemma clears : ∃ a, g.Clear a := by
  let f (n : ℕ) : Apron :=
    ⟨1 / ((n:ℝ) + 2), ⟨1 / ((n:ℚ) + 2), by push_cast; rfl⟩, by positivity,
      (div_lt_one (by positivity)).mpr (by linarith)⟩
  have t : Tendsto (fun n => (f n).γ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have l x : Tendsto (fun n => (f n).lo x) atTop (𝓝 x) := by
    simpa [Apron.lo] using ((t.const_sub 1).const_mul x)
  have h x : Tendsto (fun n => (f n).hi x) atTop (𝓝 x) := by
    simpa [Apron.hi] using ((t.const_add 1).const_mul x)
  have : ∀ᶠ n in atTop, g.Clear (f n) := by
    simp only [Clear, eventually_and, eventually_all]
    exact ⟨fun i d => ⟨(l _).eventually (lt_mem_nhds (g.domain i d).1),
        (h _).eventually (gt_mem_nhds (g.domain i d).2)⟩,
      fun i => (h _).eventually (gt_mem_nhds (g.start_low i)),
      fun i d k => (l _).eventually (lt_mem_nhds (g.high i k)),
      fun i d e k => (h _).eventually_lt (l _) (g.angle_strict i k)⟩
  obtain ⟨n, hn⟩ := this.exists
  exact ⟨_, hn⟩

end Grid

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Pricing
