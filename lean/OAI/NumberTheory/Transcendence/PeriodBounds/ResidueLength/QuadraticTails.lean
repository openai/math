module

public import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Truncation

/-!
# Budgeted quadratic tails

A bookkeeping layer over `tailNorm` from Schanuel.Growth.
In `Rapid x y B ε`, B is a budget at the scale of the
distance; ε is an error. The tail fee beyond t B is bounded
by a decreasing envelope B / (1+t) plus ε.
For the chain arguments used in the proof and applications
of *Arithmetic estimates* §H3a, budgets and errors both compose simply by *addition*.

Note: when using `ShiftedLattice.clipTail`, for type inference one may need to write
`@tailNorm X _ inferInstance _` (the `Space` argument).
`Rapid` itself typically doesn't need such qualification.

This file contains lemmas and proofs adapting corresponding
ones for the qualitative predicate `VanishingTail` in
Schanuel.CAT.Tail; see project credits as there.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.CAT OAI.NumberTheory.Transcendence.Schanuel.Circuit
open MeasureTheory
open scoped unitInterval

structure Rapid {X : Type*} [MetricSpace X] [Space X] [Tail X] (x y : X) (B ε : ℝ) : Prop where
  nonneg : 0 ≤ B
  error_nonneg : 0 ≤ ε
  bound (t : ℝ) (ht : 0 ≤ t) : tailNorm x y (t * B) ≤ B / (1 + t) + ε

variable {B D ε δ : ℝ}

namespace Rapid

section

variable {X : Type*} [MetricSpace X] [Space X] [Tail X] {x y z w : X}

lemma strike (h : Rapid x y B ε) (t : ℝ) (ht : 0 ≤ t) {s : ℝ} (hs : t * B ≤ s) :
    tailNorm x y s ≤ B / (1 + t) + ε :=
  (tailNorm_antitone x y hs).trans (h.bound t ht)

lemma dist_le (h : Rapid x y B ε) : dist x y ≤ B + ε := by
  simpa using h.bound 0 le_rfl

lemma mono (h : Rapid x y B ε) (a : B ≤ D) (b : ε ≤ δ) : Rapid x y D δ where
  nonneg := h.nonneg.trans a
  error_nonneg := h.error_nonneg.trans b
  bound t ht :=
    (h.strike t ht (mul_le_mul_of_nonneg_left a ht)).trans (by gcongr)

lemma of_dist_le (h : dist x y ≤ ε) : Rapid x y 0 ε where
  nonneg := le_rfl
  error_nonneg := dist_nonneg.trans h
  bound _ _ := by simpa

lemma refl (x : X) : Rapid x x 0 0 := of_dist_le (dist_self x).le

@[symm]
lemma symm (h : Rapid x y B ε) : Rapid y x B ε where
  nonneg := h.nonneg
  error_nonneg := h.error_nonneg
  bound t ht := (tailNorm_comm y x _).le.trans (h.bound t ht)

lemma trans (h : Rapid x y B ε) (g : Rapid y z D δ) : Rapid x z (B + D) (ε + δ) where
  nonneg := add_nonneg h.nonneg g.nonneg
  error_nonneg := add_nonneg h.error_nonneg g.error_nonneg
  bound t ht := by
    rw [mul_add, add_div, add_add_add_comm]
    exact (tailNorm_triangle x y z (mul_nonneg ht h.nonneg) (mul_nonneg ht g.nonneg)).trans
      (add_le_add (h.bound t ht) (g.bound t ht))

lemma perturb (h : Rapid x y B ε) (a : dist z x + dist w y + ε ≤ δ) : Rapid z w B δ where
  nonneg := h.nonneg
  error_nonneg := le_trans (add_nonneg (by positivity) h.error_nonneg) a
  bound t ht := by
    linarith only [a, h.bound t ht, (abs_le.mp (tailNorm_lip_pair z w x y (t * B))).2]

lemma chord (h : Rapid x y B ε) (g : Rapid z w B ε) (u : I) :
    Rapid (chord x z u) (chord y w u) B ε where
  nonneg := h.nonneg
  error_nonneg := h.error_nonneg
  bound t ht := by
    refine (tFee_chord_le' ..).trans ?_
    have := sub_nonneg.mpr u.2.2
    have hu := u.2.1
    linear_combination (1 - (u : ℝ)) * h.bound t ht + (u : ℝ) * g.bound t ht

lemma wCenter [WSpace X] [WTail X] (f g : C(Circle, X))
    (h : ∀ z, Rapid (f z) (g z) B ε) : Rapid (wCenter f) (wCenter g) B ε where
  nonneg := (h 1).nonneg
  error_nonneg := (h 1).error_nonneg
  bound t ht := by
    refine (tailNorm_wCenter_le ..).trans ?_
    calc
      _ ≤ ∫ _ : Circle, (B / (1 + t) + ε) ∂OAI.Analysis.Harmonic.circleMeasure :=
        integral_mono (loop_integrable (by fun_prop)) (integrable_const _)
          fun z => (h z).bound t ht
      _ = _ := by simp

lemma compare {Y : Type*} [MetricSpace Y] [Space Y] [Tail Y] {v w : Y}
    (h : Rapid x y B ε) (h' : ∀ s, 0 ≤ s → tailNorm v w s ≤ tailNorm x y s) :
    Rapid v w B ε where
  nonneg := h.nonneg
  error_nonneg := h.error_nonneg
  bound t ht := (h' _ (mul_nonneg ht h.nonneg)).trans (h.bound t ht)

lemma of_decay (h : dist x y ≤ B)
    (decay : ∀ s : ℝ, 0 ≤ s → s * tailNorm x y s ≤ B ^ 2) :
    Rapid x y (2 * B) 0 := by
  have hB := dist_nonneg.trans h
  refine ⟨by positivity, le_rfl, fun t ht => ?_⟩
  have ha := (tailNorm_le_dist x y (t * (2 * B))).trans h
  suffices b : t * tailNorm x y (t * (2 * B)) ≤ B by
    rw [add_zero, le_div_iff₀ (by positivity)]
    linear_combination ha + b
  rcases hB.eq_or_lt with rfl | pos
  · exact mul_nonpos_of_nonneg_of_nonpos ht ha
  apply le_of_mul_le_mul_left _ pos
  linear_combination decay (t * (2 * B)) (by positivity) / 2 + sq_nonneg B / 2

end

variable {R : Type*} [GateSystem R] {V : R → Type*} [Wires V]
    [∀ A, MetricSpace (V A)] [∀ A, Space (V A)] [∀ A, Tail (V A)] [MassTail V]
    {A C : R} {x y : V A} {z w : V C}

lemma run (h : Rapid x y B ε) (g : A ⇝ C) : Rapid (run g x) (run g y) B ε :=
  h.compare fun _ _ => (tailNorm_run ..).le

lemma pack_right (h : Rapid x y B ε) (z : V C) : Rapid (x ⊠ z) (y ⊠ z) B ε :=
  h.compare fun _ _ => (tailNorm_pack_right ..).le

lemma pack_left (x : V A) (h : Rapid z w B ε) : Rapid (x ⊠ z) (x ⊠ w) B ε :=
  h.compare fun _ _ => (tailNorm_pack_left ..).le

lemma pack (h : Rapid x y B ε) (g : Rapid z w D δ) :
    Rapid (x ⊠ z) (y ⊠ w) (B + D) (ε + δ) :=
  (h.pack_right z).trans (g.pack_left y)

end Rapid

/-! ## The clip fee of a priced book -/

open ShiftedLattice

attribute [local instance] clipTail

variable {X : Type*} [Lattice X] [Book X] [MetricSpace X] [Priced X] [sp : Space X]

lemma tail_fee (x y : X) {s : ℝ} (hs : 0 ≤ s) : @tailNorm X _ sp _ x y s = dist x (clip x y s) := by
  rw [tailNorm_clip_def, max_eq_left hs]

lemma tail_fee_sq (x y : X) {s : ℝ} (hs : 0 ≤ s) :
    @tailNorm X _ sp _ x y s ^ 2 = tail x y s ^ 2 + tail y x s ^ 2 := by
  rw [tail_fee x y hs, dist_clip_sq x y hs]

lemma fee_gap_bound (x y : X) {s : ℝ} (hs : 0 ≤ s) :
    dist x y ^ 2 ≤ 2 * s * (gap x y + gap y x) + @tailNorm X _ sp _ x y s ^ 2 := by
  have h := (clip_strip x y hs).symm.sq_sub x y
  rw [dist_self] at h
  rw [tail_fee x y hs]
  linarith only [h, sq_nonneg (dist y (clip x y s))]

namespace Rapid

variable {x y : X}

lemma of_strip (h : Strip x y B) : Rapid x y B 0 := by
  have hn := h.nonneg
  have hz : @tailNorm X _ sp _ x y B = 0 := by rw [tail_fee x y hn, h.clip_eq, dist_self]
  refine ⟨hn, le_rfl, fun t ht => ?_⟩
  rw [add_zero]
  rcases le_total B (t * B) with he | he
  · exact ((tailNorm_antitone x y he).trans_eq hz).trans (by positivity)
  have hu := (abs_le.mp (@tailNorm_lip X _ sp _ x y (t * B) B)).2
  rw [hz, sub_zero, abs_of_nonpos (sub_nonpos.mpr he)] at hu
  refine hu.trans ?_
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [mul_nonneg (sq_nonneg t) hn]

lemma clip (h : Rapid x y B ε) {s : ℝ} (hs : 0 ≤ s) : Rapid (clip x y s) y B ε := by
  refine h.compare fun t ht => ?_
  rw [tail_fee _ _ ht, tail_fee _ _ ht]
  rcases le_total s t with l | l
  · rw [((clip_strip x y hs).mono l).clip_eq, dist_self]
    exact dist_nonneg
  · have := dist_clip_le x y (ShiftedLattice.clip x y t) y s s
    rw [((clip_strip x y ht).mono l).clip_eq] at this
    exact (clip_nearest (clip_strip x y ht) _).trans (by simpa using this)

/-- Reading distances back from gap tests. -/
lemma score (h : Rapid x y B ε) {t : ℝ} (ht : 0 ≤ t) :
    dist x y ^ 2 ≤
      2 * (t * B) * (gap x y + gap y x) + (B / (1 + t) + ε) ^ 2 := by
  refine (fee_gap_bound x y (mul_nonneg ht h.nonneg)).trans (add_le_add le_rfl ?_)
  exact pow_le_pow_left₀ (tailNorm_nonneg ..) (h.bound t ht) 2

/-- Small L¹ implies small L², up to existing error ε.
Scale-independent cubic modulus. -/
lemma read (h : Rapid x y B ε) {a : ℝ} (ha : 0 < a)
    (hg : gap x y + gap y x ≤ a ^ 3 * B) :
    dist x y ≤ 2 * a * B + ε := by
  have hB := h.nonneg
  have he := h.error_nonneg
  refine le_of_sq_le_sq ((h.score (show 0 ≤ a⁻¹ by positivity)).trans ?_) (by positivity)
  calc
    _ ≤ 2 * (a⁻¹ * B) * (a ^ 3 * B) + (a * B + ε) ^ 2 := by
      have : B / (1 + a⁻¹) ≤ a * B := by
        field_simp
        nlinarith
      gcongr
    _ ≤ _ := by
      have : 2 * (a⁻¹ * B) * (a ^ 3 * B) = 2 * (a * B) ^ 2 := by
        field_simp
      rw [this]
      nlinarith only [mul_nonneg (mul_nonneg ha.le hB) he, sq_nonneg (a*B)]

end Rapid
end OAI.NumberTheory.Transcendence.PeriodBounds
