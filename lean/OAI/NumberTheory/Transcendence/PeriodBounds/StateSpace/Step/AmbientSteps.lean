module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Crop
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Ambient
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.CropCross

/-!
# Length and splitting on stages
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Steps

variable [DigitBand.CropFacts] [AmbientLaw]
variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]

variable {B C : DigitBand ι}

lemma steps_embed (c : ι → ℤ) {B : DigitBand ι} (hl : B.lo ≤ c) (hh : c ≤ B.hi) :
    steps A t c = embed t (B.steps A t c) := by
  unfold steps
  refine (holds_of_tendsto (tendsto_const_nhds.congr' ?_)).form
  filter_upwards [B.eventually_radial.filter_mono filt_le] with n hn
  rw [← DigitBand.grow_steps hn t c hl hh, embed_grow]

lemma steps_lives (c : ι → ℤ) : (steps A t c).Lives := by
  rw [steps_embed c (B := fun i => Region.point (c i))
    (fun _ => le_rfl) (fun _ => le_rfl)]
  exact embed_lives _

lemma restrict_steps (c : ι → ℤ) (B : DigitBand ι) :
    (steps A t c).restrict B = B.steps A t c := by
  let C : DigitBand ι := fun i => Region.point (c i)
  have h : C ≤ B ⊔ C := le_sup_right
  rw [steps_embed c (fun i => (h i).1) (fun i => (h i).2), restrict_le_embed le_sup_left,
    DigitBand.crop_steps]

lemma step_lives (j : ℤ) : (step A t ι j).Lives := by
  exact steps_lives _

lemma restrict_step (j : ℤ) (B : DigitBand ι) :
    (step A t ι j).restrict B = B.step A t j := by
  exact restrict_steps _ _

omit [A.FlagInterpolation] [A.Fold] [DigitBand.CropFacts] [AmbientLaw] in
lemma sub_grow (t : Therm) (k : B ≤ C) (x y : A (Labels B)) :
    A.length (DigitBand.grow t k x) - A.length (DigitBand.grow t k y) =
      A.length x - A.length y := by
  simp only [DigitBand.grow, DigitBand.Parts.length_splice]
  ring

omit [AmbientLaw] in
lemma len_grow (t : Therm) (k : B ≤ C) (hz : B.HoldsZero) (x : A (Labels B)) :
    C.len t (DigitBand.grow t k x) = B.len t x := by
  rw [DigitBand.len, DigitBand.step, ← DigitBand.grow_steps k t (fun _ => 0) hz.1 hz.2]
  exact sub_grow ..

lemma length_embed {B : DigitBand ι} (hl : B.lo ≤ 0) (hh : 0 ≤ B.hi) (x : A (Labels B)) :
    (embed t x).length = B.len t x := by
  unfold length rho
  refine (tendsto_const_nhds.congr' ?_).limUnder_eq
  filter_upwards [B.eventually_radial] with n hn
  rw [restrict_ge_embed hn, len_grow t hn ⟨hl,hh⟩]

lemma eventually_length_embed {B : DigitBand ι} (x : A (Labels B)) :
    ∀ᶠ C : DigitBand ι in atTop, C.len t ((embed t x).restrict C) = (embed t x).length := by
  filter_upwards [DigitBand.eventually_zero, eventually_ge_atTop B] with C hz k
  rw [← embed_grow k x, restrict_embed, length_embed hz.1 hz.2]

lemma length_embed_sub {B : DigitBand ι} (x y : A (Labels B)) :
    (embed t x).length - (embed t y).length = A.length x - A.length y := by
  obtain ⟨n,k⟩ := B.eventually_radial.exists
  have hz := DigitBand.radial_zero (ι := ι) n
  rw [← embed_grow k x, ← embed_grow k y, length_embed hz.1 hz.2, length_embed hz.1 hz.2,
    DigitBand.len, DigitBand.len, sub_sub_sub_cancel_right, sub_grow]

lemma length_steps {ι : Type} [Fintype ι] (c : ι → ℤ) :
    (steps A t c).length = -(∑ i, t.width * c i * Real.log Digit.val) := by
  let C : DigitBand ι := fun i => Region.point (c i)
  obtain ⟨n,h⟩ := C.eventually_radial.exists
  have hz := DigitBand.radial_zero (ι := ι) n
  have high (d : ι → ℤ) (hl : (radial n).lo ≤ d) (hh : d ≤ (radial n).hi) (i : ι) :
      (((radial n).high d i).len : ℝ) = n - (d i:ℝ) := by
    have hl : -(n:ℤ) ≤ d i := hl i
    have hh : d i ≤ n := hh i
    exact_mod_cast (show (_:ℤ) = n - d i by
      rw [Region.len_int]
      simp [min_eq_right hh, max_eq_right hl])
  have l (i) : (radial n).lo i ≤ c i := (h i).1
  have u (i) : c i ≤ (radial n).hi i := (h i).2
  rw [steps_embed c l u, length_embed hz.1 hz.2, DigitBand.len,
    DigitBand.length_steps, DigitBand.length_step]
  simp only [width_labels, high c l u, high (fun _ => 0) hz.1 hz.2, Int.cast_zero,
    Finset.sum_sub_distrib, sub_zero, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

lemma length_step (j : ℤ) :
    (step A t ι j).length = -(Nat.card ι * t.width * j * Real.log Digit.val) := by
  let := Fintype.ofFinite ι
  rw [step, length_steps]
  simp [Nat.card_eq_fintype_card]
  ring

lemma splitsLow_embed {B : DigitBand ι} (x : A (Labels B)) {c : ι → ℤ}
      (h : c ≤ B.lo) (C : DigitBand ι) :
    (C.cut c).SplitsLow t ((embed t x).restrict C) 0 := by
  rw [← embed_grow (le_sup_left (b := C)) x, restrict_le_embed le_sup_right]
  exact DigitBand.splits_crop (s := .low) _ (DigitBand.splitsLow_grow _ x h)

lemma splitsHigh_embed {B : DigitBand ι} (x : A (Labels B)) {c : ι → ℤ}
      (h : B.hi ≤ c) (C : DigitBand ι) :
    (C.cut c).SplitsHigh t ((embed t x).restrict C) 0 := by
  rw [← embed_grow (le_sup_left (b := C)) x, restrict_le_embed le_sup_right]
  exact DigitBand.splits_crop (s := .high) _ (DigitBand.splitsHigh_grow _ x h)

end Steps

theorem StepLaw.of_prerequisites [DigitBand.CropFacts] [AmbientLaw] : StepLaw where
  steps_lives := Steps.steps_lives
  steps_embed := Steps.steps_embed
  restrict_steps := Steps.restrict_steps
  step_lives := Steps.step_lives
  restrict_step := Steps.restrict_step
  length_step := Steps.length_step
  length_steps := Steps.length_steps
  length_embed_sub := Steps.length_embed_sub
  length_embed := Steps.length_embed
  eventually_length_embed := Steps.eventually_length_embed
  splitsLow_embed := Steps.splitsLow_embed
  splitsHigh_embed := Steps.splitsHigh_embed

end OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace
