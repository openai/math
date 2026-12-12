module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Calculus

/-!
# Specializing disks and turns

*Arithmetic estimates*, §10.1. Physical s; phase parameter in radians on the log-w cover.
Quantitative at a single k, and limit form over a filter. Distances in the
Arena of `PeriodBounds.D`, so the smallness bound is ε √log(k).
Explicitly, `sample` will use the seeds at
(s, exp(-C k + i θ)) with the Puiseux label identification using
- C k + i θ.

Compare `OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram`, specializing disks there
(`Spot`, lens etc.; `Relics.Center` for constant anchor example).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open OAI.NumberTheory.Transcendence.Schanuel.CAT Arena Filter

/-- Domain for the specializing disk when the circle has radius exp(-S). -/
def specDom (S : ℝ) : Set ℂ := Metric.closedBall 0 (Real.exp (-4*S/5))

lemma specDom_circle {S : ℝ} (hS : 0 ≤ S) {s : ℂ} (h : ‖s‖ = Real.exp (-S)) :
    s ∈ specDom S := by
  rw [specDom, Metric.mem_closedBall, dist_zero_right, h, Real.exp_le_exp]
  linarith

lemma specDom_zero (S : ℝ) : 0 ∈ specDom S :=
  Metric.mem_closedBall_self (Real.exp_pos _).le

section Single

variable [Digit] {A : Arena} {X : Type} [AddCommGroup X]

/-- Specializing disk, possibly checking the circle only in a sector.
Doesn't require sample correctness off the circle. -/
structure SpecAt (T k S C' ε : ℝ) (sample : ℂ → ℝ → A X) (Y : ℂ → A X)
    (sector : Set ℝ := Set.univ) : Prop where
  holo : WHolo Y (specDom S)
  caps : ∀ s ∈ specDom S, Caps 0 T (Y s)
  circle : ∀ s, ‖s‖ = Real.exp (-S) → ∀ θ ∈ sector,
    dist (Y s) (sample s θ) ≤ ε * √(Real.log k)
  center : ∀ s, ‖s‖ ≤ Real.exp (-C' * k) → dist (Y s) (Y 0) ≤ ε * √(Real.log k)

lemma SpecAt.weaken {T k S C' ε C'' ε' : ℝ} {sample : ℂ → ℝ → A X} {Y : ℂ → A X}
    {d d' : Set ℝ} (h : SpecAt T k S C' ε sample Y d)
    (hC : C'*k ≤ C''*k) (he : ε ≤ ε') (hd : d' ⊆ d) :
    SpecAt T k S C'' ε' sample Y d' where
  holo := h.holo
  caps := h.caps
  circle s hs θ hθ :=
    (h.circle s hs θ (hd hθ)).trans (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _))
  center s hs :=
    (h.center s (hs.trans (Real.exp_le_exp.mpr (by linarith)))).trans
      (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _))

end Single

section Limits

variable [Digit] {ι : Type} {A : ι → Arena} {X : ι → Type} [∀ i, AddCommGroup (X i)]

/-- Specializing disk with center exponent C'. In the application that
exponent is positive and k → ∞. -/
def SpecDisk (l : Filter ι) (T : ℝ) (k S : ι → ℝ) (C' : ℝ)
    (sample : ∀ i, ℂ → ℝ → A i (X i)) (Y : ∀ i, ℂ → A i (X i))
    (sector : ι → Set ℝ := fun _ => Set.univ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l,
    SpecAt T (k i) (S i) C' ε (sample i) (Y i) (sector i)

lemma SpecDisk.mono {l : Filter ι} {T : ℝ} {k S : ι → ℝ} {C' C'' : ℝ}
    {sample : ∀ i, ℂ → ℝ → A i (X i)} {Y : ∀ i, ℂ → A i (X i)} {sector : ι → Set ℝ}
    (h : SpecDisk l T k S C' sample Y sector)
    (hk : ∀ᶠ i in l, 0 ≤ k i) (hC : C' ≤ C'') :
    SpecDisk l T k S C'' sample Y sector := by
  intro ε hε
  filter_upwards [h ε hε, hk] with i hi hk
  exact hi.weaken (mul_le_mul_of_nonneg_right hC hk) le_rfl (Set.Subset.refl _)

end Limits

/-- Each orbit of full turns meets the sector. -/
def TurnSector (d : Set ℝ) : Prop :=
  ∀ θ : ℝ, ∃ n : ℤ, θ + n • (2 * Real.pi) ∈ d

lemma turnSector_cycle (a : ℝ) : TurnSector (Set.Ico a (a + 2 * Real.pi)) :=
  fun θ => (existsUnique_add_zsmul_mem_Ico (by positivity) θ a).exists

/-- *Arithmetic estimates* 21457–61, both assertions. -/
def TurnClaim : Prop :=
  ∀ [Digit] {ι : Type} (l : Filter ι) {A : ι → Arena} {X : ι → Type}
    [∀ i, AddCommGroup (X i)]
    (T : ℝ) (k S : ι → ℝ) (C' : ℝ) (sample : ∀ i, ℂ → ℝ → A i (X i)),
    -- If samples are unchanged up to o(1) by arbitrary turns,
    -- one can check in a fundamental sector.
    ((∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ s : ℂ, ‖s‖ = Real.exp (-S i) →
          ∀ (θ : ℝ) (n : ℤ),
          dist (sample i s θ) (sample i s (θ + n • (2 * Real.pi))) ≤ ε * √(Real.log (k i))) →
      ∀ Y d, (∀ᶠ i in l, TurnSector (d i)) →
        (SpecDisk l T k S C' sample Y ↔ SpecDisk l T k S C' sample Y d)) ∧
    -- If all samples agree up to o(1) with one capped state, can take constant disk.
    (∀ y : ∀ i, A i (X i),
      (∀ᶠ i in l, Caps 0 T (y i)) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ s : ℂ, ‖s‖ = Real.exp (-S i) →
          ∀ θ, dist (sample i s θ) (y i) ≤ ε * √(Real.log (k i))) →
      SpecDisk l T k S C' sample (fun i _ => y i))

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
