module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Calculus
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.Barycenter

/-!
# Barycenters, length and entropy
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Arena

open SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel.Circuit MeasureTheory
open scoped Alphabet

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem real_int {g : Ω → ℝ} (hg : IsL1 μ g) : Integrable g μ := by
  rw [← integrable_norm_iff hg.meas]
  simpa only [dist_zero_right] using hg.int 0

variable [Digit] {A : Arena} {X Y : Type}

private theorem pack_isometry :
    Isometry (fun p : WithLp 2 (A X × A Y) => p.fst ⊠ p.snd) :=
  .of_dist_eq fun _ _ => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    ((sq_pack ..).trans (prod_dist_sq ..).symm)

variable [IsProbabilityMeasure μ] {x : Ω → A X} {y : Ω → A Y}

theorem isL1_pack (hx : IsL1 μ x) (hy : IsL1 μ y) :
    IsL1 μ (fun t => x t ⊠ y t) :=
  (hx.prod hy).map pack_isometry.lipschitzWith

theorem bary_pack (hx : IsL1 μ x) (hy : IsL1 μ y) :
    bary μ (fun t => x t ⊠ y t) = bary μ x ⊠ bary μ y := by
  have h := (hx.prod hy).isometry_bary pack_isometry
  rw [hx.prod_bary hy] at h
  exact h.symm

theorem integrable_length (hx : IsL1 μ x) :
    Integrable (fun t => A.length (x t)) μ :=
  real_int (hx.map (A.lipschitz_length X))

theorem length_bary (hx : IsL1 μ x) :
    A.length (bary μ x) = ∫ t, A.length (x t) ∂μ :=
  hx.jensen (integrable_length hx) (fun v s => A.length v = s)
    (isClosed_eq (A.continuous_length.comp continuous_fst) continuous_snd)
    (by rintro _ _ _ _ rfl rfl _; exact A.length_chord ..)
    (ae_of_all _ fun _ => rfl)

variable [Facts]

theorem caps_bary [AddCommGroup X] (hx : IsL1 μ x) {l u : ℝ}
    (hc : ∀ᵐ t ∂μ, Caps l u (x t)) : Caps l u (bary μ x) :=
  hx.bary_mem (isClosed_caps _ _) (fun _ h _ h' => Caps.chord h h') hc

theorem integrable_entropy (hx : IsL1 μ x) (f : X → Y) :
    Integrable (fun t => entropy (x t) f) μ :=
  letI := A.alphabet (bary μ x)
  real_int (hx.map (lipschitz_entropy f))

theorem entropy_bary (hx : IsL1 μ x) (f : X → Y) :
    entropy (bary μ x) f ≤ ∫ t, entropy (x t) f ∂μ :=
  hx.jensen (integrable_entropy hx f) (fun v s => entropy v f ≤ s)
    (isClosed_le ((continuous_entropy f).comp continuous_fst) continuous_snd)
    (fun _ _ _ _ h h' t => (entropy_chord ..).trans
      (add_le_add
        (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr t.2.2))
        (mul_le_mul_of_nonneg_left h' t.2.1)))
    (ae_of_all _ fun _ => le_rfl)

theorem integrable_defect [AddCommGroup Y]
    (hx : IsL1 μ x) (hy : IsL1 μ y) (f : X → Y) :
    Integrable (fun t => defect f (x t) (y t)) μ :=
  (integrable_entropy (isL1_pack hx hy) _).add (integrable_length hy)

theorem defect_bary [AddCommGroup Y]
    (hx : IsL1 μ x) (hy : IsL1 μ y) (f : X → Y) :
    defect f (bary μ x) (bary μ y) ≤ ∫ t, defect f (x t) (y t) ∂μ := by
  have hp := isL1_pack hx hy
  unfold defect
  rw [← bary_pack hx hy, length_bary hy, integral_add (integrable_entropy hp _) (integrable_length hy)]
  exact add_le_add (entropy_bary hp _) le_rfl
