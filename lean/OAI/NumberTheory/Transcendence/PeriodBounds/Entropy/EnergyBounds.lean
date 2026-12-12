module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.BundleGrade
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.EnergyLaws

/-!
# Energy: splitting and grading do not increase the fee

Applies on pure wires. Packed-output form.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Arena

open SurfaceEnergy SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped unitInterval

variable [Digit] {A : Arena}
variable {Q K : Type} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type}
variable {P : ι → Port S}

private theorem flip_fee (p : Prices P (A (Q × K))) (n : ℕ) (x : ι → A (Q × K)) :
    fee P (A.flipPair n ∘ x) = fee P x :=
  p.twist x (g := fun _ => A.flipPair n) (IsLocallyConstant.const _)
    (fun _ => A.wMap_flipPair _) (fun _ => A.isometry_flipPair _)

variable [Alphabet Q] [Alphabet K] [PureSpace (A (Q × K))]
variable [Charge.{1}] [Facts]
variable [IsSurface S] [CompactSpace S] [Finite ι]

private theorem both (hP : Legal P) (x : ι → A (Q × K)) :
    fee P (splitState ∘ x) ≤ fee P x ∧ fee P (grade ∘ x) ≤ fee P x := by
  have p := Charge.for_fee hP (A (Q × K))
  let s := {y : ι → A (Q × K) | fee P y ≤ fee P x}
  have hc : IsClosed s := isClosed_le p.continuous continuous_const
  have hg : ∀ y ∈ s, ∀ z ∈ s, ∀ t : I, (fun i => chord (y i) (z i) t) ∈ s := by
    intro y hy z hz t
    change fee P _ ≤ fee P x
    change fee P y ≤ fee P x at hy
    change fee P z ≤ fee P x at hz
    refine (p.convex ..).trans ?_
    have h₁ := sub_nonneg.mpr t.2.2
    have h₂ := t.2.1
    linear_combination (1 - (t : ℝ)) * hy + (t : ℝ) * hz
  have hf : ∀ n, ∀ y ∈ s, A.flipPair n ∘ y ∈ s :=
    fun n y hy => (flip_fee p n y).le.trans hy
  have he : ∀ v, (fun _ => v) ∈ s :=
    fun v => (p.const v).le.trans (p.nonneg x)
  exact ⟨split_preserves_family hc hg hf x (le_refl (fee P x)),
    grade_preserves_family hc hg hf he x (le_refl (fee P x))⟩

theorem split_le_fee (hP : Legal P) (x : ι → A (Q × K)) :
    fee P (splitState ∘ x) ≤ fee P x := (both hP x).1

theorem grade_le_fee (hP : Legal P) (x : ι → A (Q × K)) :
    fee P (grade ∘ x) ≤ fee P x := (both hP x).2
