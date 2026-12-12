module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.EnergyLaws
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# EmbeddingLaw, chords and rate uniqueness

Helpers for using the first variation of the hole energy (§C of *Arithmetic estimates*).
Here use just the right derivative on each chord, and the corresponding
mean value theorem.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

@[simp] theorem step_zero : step 0 = 0 := projIcc_of_mem _ ⟨le_rfl, zero_le_one⟩
@[simp] theorem step_one : step 1 = 1 := projIcc_of_mem _ ⟨zero_le_one, le_rfl⟩
@[simp] theorem step_val (t : I) : step t = t := projIcc_of_mem _ t.prop
theorem coe_step {t : ℝ} (ht : t ∈ I) : (step t : ℝ) = t :=
  congrArg Subtype.val (projIcc_of_mem _ ht)

@[fun_prop] theorem continuous_step : Continuous step :=
  continuous_projIcc (h := zero_le_one)

theorem step_sub (t : ℝ) : step (1 - t) = σ (step t) := by
  apply Subtype.ext
  change max 0 (min 1 (1 - t)) = 1 - max 0 (min 1 t)
  grind

variable {X Y : Type*} [MetricSpace X] [Space X] [MetricSpace Y] [Space Y]

section
variable {ι : Type*}

@[simp] theorem slide_zero (a b : ι → X) : slide a b 0 = a := by ext; simp [slide]
@[simp] theorem slide_one (a b : ι → X) : slide a b 1 = b := by ext; simp [slide]
@[simp] theorem slide_same (a : ι → X) (t : ℝ) : slide a a t = a := by ext; simp [slide]
theorem slide_sub (a b : ι → X) (t : ℝ) : slide a b (1 - t) = slide b a t := by
  ext; rw [slide, step_sub, chord_symm, slide]

@[fun_prop] theorem continuous_slide (a b : ι → X) : Continuous (slide a b) := by
  unfold slide
  fun_prop

theorem slide_right (a b : ι → X) {t : ℝ} (ht : 1 ≤ t) : slide a b t = b := by
  ext; rw [slide, show step t = 1 from projIcc_of_right_le _ ht, chord_one]

theorem slide_again (a b : ι → X) {s t : ℝ} (ht : t ∈ Ico 0 1) (hs : t ≤ s) :
    slide (slide a b t) b ((s - t) / (1 - t)) = slide a b s := by
  have hp := sub_pos.mpr ht.2
  rcases le_total s 1 with hs' | hs'
  · ext i
    set u := (s - t) / (1 - t)
    have hu : u ∈ I := ⟨div_nonneg (by linarith) hp.le, (div_le_one hp).mpr (by linarith)⟩
    have he : step s = Icc.convexComb (step t) 1 (step u) := by
      apply Subtype.ext
      rw [Icc.coe_convexComb, coe_step hu, coe_step ⟨ht.1.trans hs, hs'⟩,
        coe_step (Ico_subset_Icc_self ht)]
      change s = (1 - u) * t + u * 1
      linear_combination -(div_mul_cancel₀ (s - t) hp.ne')
    simp only [slide, he, chord_convexComb, chord_one]
  · rw [slide_right a b hs', slide_right _ _ ((one_le_div hp).mpr (by linarith))]

theorem map_slide {f : X → Y} (hf : Isometry f) (a b : ι → X) (t : ℝ) :
    f ∘ slide a b t = slide (f ∘ a) (f ∘ b) t :=
  funext fun _ => hf.map_chord ..

end

theorem flux.map {f : X → Y} (hf : Isometry f) (u : S → X) (p : Port S) (x y : X) :
    flux (f ∘ u) p (f x) (f y) = flux u p x y := by
  simp [flux, force, ← hf.map_chord, hf.dist_eq]

theorem flux.congr {u : S → X} {v : T → X} {p : Port S} {q : Port T}
    (h : ∀ z, ∀ᶠ s in 𝓝[>] (0 : ℝ), u (p.read s z) = v (q.read s z))
    (x y : X) : flux u p x y = flux v q x y := by
  have eq : force u p x y = force v q x y := by
    ext z
    apply congrArg lim
    apply Filter.map_congr
    filter_upwards [h z] with s hs
    simp only [hs]
  rw [flux, eq, flux]

@[simp] theorem force_same (u : S → X) (p : Port S) (x : X) :
    force u p x x = fun _ => 0 := by
  ext
  simp [force]; exact tendsto_const_nhds.limUnder_eq

@[simp] theorem flux_same (u : S → X) (p : Port S) (x : X) :
    flux u p x x = 0 := by simp [flux]

variable [WSpace X] [WSpace Y] {ι κ : Type} {P : ι → Port S} {Q : κ → Port T}

variable {J : (ι → X) → ℝ}

theorem Rate.right (h : Rate P J)
    (a b : ι → X) {t : ℝ} (ht : t ∈ Ico 0 1) {f : S → X} (hf : Filled P (slide a b t) f) :
    HasDerivWithinAt (fun s => J (slide a b s))
      (-(∑' i, flux f (P i) (slide a b t i) (b i)) / (1 - t)) (Ici t) t := by
  let r := fun s : ℝ => (s - t) / (1 - t)
  have hr : HasDerivWithinAt r (1 / (1 - t)) (Ici t) t :=
    ((hasDerivWithinAt_id _ _).sub_const _).div_const _
  have hm : MapsTo r (Ici t) (Ici 0) := fun s hs =>
    div_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ht.2.le)
  have hd : HasDerivWithinAt (fun s => J (slide (slide a b t) b s))
      (-(∑' i, flux f (P i) (slide a b t i) (b i))) (Ici 0) (r t) := by
    rw [show r t = 0 by simp [r]]
    exact h.value _ _ hf
  have c := hd.comp t hr hm
  rw [mul_one_div] at c
  exact c.congr_of_mem (fun s hs => congrArg J (slide_again a b ht hs).symm) self_mem_Ici

theorem Rate.cont (h : Rate P J) (sol : ∀ a : ι → X, ∃ f, Filled P a f)
    (a b : ι → X) : ContinuousOn (fun s => J (slide a b s)) (Icc 0 1) := by
  have R (a b : ι → X) (t : ℝ) (ht : t ∈ Icc 0 1) :
      ContinuousWithinAt (fun s => J (slide a b s)) (Ici t) t := by
    rcases ht.2.eq_or_lt with he | ht'
    · subst t
      exact continuousWithinAt_const.congr_of_mem
        (fun s hs => congrArg J (slide_right a b hs)) self_mem_Ici
    obtain ⟨f,hf⟩ := sol (slide a b t)
    exact (h.right a b ⟨ht.1,ht'⟩ hf).continuousWithinAt
  intro t ht
  have L : ContinuousWithinAt (fun s => J (slide a b s)) (Iic t) t := by
    have h' : 1 - t ∈ Icc 0 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    simpa [Function.comp_def, slide_sub] using
      (R b a _ h').comp (f := fun s => 1 - s) (s := Iic t)
        (by fun_prop) (fun s hs => sub_le_sub_left (show s ≤ t from hs) 1)
  exact (L.union (R a b t ht)).mono (fun s _ => le_total s t)

theorem Prices.rate_zero (h : Prices P X) : Rate P (fee (X := X) P) where
  const := h.const
  value a b f hf := by
    have hf' : Filled P (slide a b 0) f := by rwa [slide_zero]
    change HasDerivWithinAt (fun s => fee P (slide a b s)) _ _ _
    simpa using h.rate a b (left_mem_Ico.mpr zero_lt_one) hf'

theorem by_rate {F : ℝ → ℝ} {M : ℝ} (h : ContinuousOn F (Icc 0 1))
    (d : ∀ t ∈ Ico (0 : ℝ) 1, ∃ x, HasDerivWithinAt F x (Ici t) t ∧ |x| ≤ M) :
    |F 1 - F 0| ≤ M := by
  choose! x hx hm using d
  simpa [Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_right_le_segment
    (C := M) h hx (fun t ht => by simpa [Real.norm_eq_abs] using hm t ht) 1
    (right_mem_Icc.mpr zero_le_one)

variable {a a' : ι → X} {b b' : κ → Y} {M : ℝ}

theorem Rate.compare {K : (κ → Y) → ℝ} (hJ : Rate P J) (hK : Rate Q K)
    (ca : ContinuousOn (fun t => J (slide a a' t)) (Icc 0 1))
    (cb : ContinuousOn (fun t => K (slide b b' t)) (Icc 0 1))
    (h : ∀ t : ℝ, t ∈ Ico 0 1 →
      ∃ f g, Filled P (slide a a' t) f ∧ Filled Q (slide b b' t) g ∧
        |(∑' i, flux f (P i) (slide a a' t i) (a' i)) -
          (∑' j, flux g (Q j) (slide b b' t j) (b' j))| ≤ (1 - t) * M) :
    |(J a' - J a) - (K b' - K b)| ≤ M := by
  rw [sub_sub_sub_comm]
  let F (t : ℝ) := J (slide a a' t) - K (slide b b' t)
  suffices |F 1 - F 0| ≤ M from by simpa [F] using this
  refine by_rate (ca.sub cb) fun t ht => ?_
  obtain ⟨f,g,hf,hg,hm⟩ := h t ht
  refine ⟨_, (hJ.right _ _ ht hf).sub (hK.right _ _ ht hg), ?_⟩
  have hp := sub_pos.mpr ht.2
  rwa [← sub_div, abs_div, ← neg_sub', abs_neg, abs_of_pos hp, div_le_iff₀' hp]

theorem Prices.compare₂ (hx : Prices P X) (hy : Prices Q Y)
    (h : ∀ t : ℝ, t ∈ Ico 0 1 →
      ∃ f g, Filled P (slide a a' t) f ∧ Filled Q (slide b b' t) g ∧
        |(∑' i, flux f (P i) (slide a a' t i) (a' i)) -
          (∑' j, flux g (Q j) (slide b b' t j) (b' j))| ≤ (1 - t) * M) :
    |(fee P a' - fee P a) - (fee Q b' - fee Q b)| ≤ M :=
  hx.rate_zero.compare hy.rate_zero
    (hx.continuous.comp (continuous_slide _ _)).continuousOn
    (hy.continuous.comp (continuous_slide _ _)).continuousOn h

theorem Rate.unique {K : (ι → X) → ℝ} [Nonempty X]
    (h : Rate P J) (sol : ∀ a : ι → X, ∃ f, Filled P a f) (h' : Rate P K) :
    J = K := by
  obtain ⟨x⟩ := ‹Nonempty X›
  ext a
  let c : ι → X := fun _ => x
  suffices |(J a - J c) - (K a - K c)| ≤ 0 from by
    simpa [c, h.const, h'.const, sub_eq_zero] using this
  refine h.compare h' (h.cont sol _ _) (h'.cont sol _ _) fun t _ => ?_
  obtain ⟨f,hf⟩ := sol (slide c a t)
  exact ⟨f,f,hf,hf, by simp⟩

theorem Rate.eq_fee [Nonempty X]
    (h : Rate P J) (sol : ∀ a : ι → X, ∃ f, Filled P a f) :
    J = fee P :=
  h.unique sol (Classical.epsilon_spec ⟨_, h⟩)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
