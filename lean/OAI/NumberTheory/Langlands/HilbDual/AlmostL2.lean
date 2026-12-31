module

public import OAI.MeasureTheory.Langlands.InvariantMapOrZero

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Ramanujan
public import OAI.NumberTheory.Langlands.BZ.TemperedTheory
public import OAI.NumberTheory.Langlands.NonarchAdmissibility
import OAI.NumberTheory.Langlands.HilbRep.SmBasic
import OAI.NumberTheory.Langlands.SmRep.Positive

/-!
# Almost-square-integrability

This is an analytic supplement to the Ramanujan theorem. We give it to
make the meaning of temperedness transparent without any convention
about induction blocks.
-/

public section

namespace OAI.NumberTheory.Langlands.HilbDual

open MeasureTheory.Langlands

open InnerProductSpace _root_.MeasureTheory

variable {K : Type} [NontriviallyNormedField K] {n : ℕ}

/-- A dense set of vectors has L^{2+} coefficients modulo center.

Since the class is unitary irreducible, center acts by unitary scalars.
For "modulo center", use one period under powers of a central element. -/
@[expose] def AlmostL2 [MeasurableSpace K] (π : HilbDual (MGL n K)) : Prop :=
  ∃ z : Kˣ, ‖(z : K)‖ < 1 ∧ ∃ D : Set π.rep, Dense D ∧ ∀ x ∈ D, ∀ y ∈ D,
    ∀ p : ℝ, 2 < p → ∀ μ : Measure (MGL n K), [IsHaarMeasureForMapOrZero μ] →
    IntegrableOn (fun g => ‖⟪x, π.rep.ρ g y⟫_ℂ‖ ^ p)
      {g | ‖(MGL.det g : K)‖ ∈ Set.Ioc (‖(z : K)‖^n) 1} μ

variable [LocalFld K] [IsUltrametricDist K]

private theorem shell_sub :
    {g : MGL n K | ‖(MGL.det g : K)‖ ∈ Set.Ioc (‖(uniformizer K : K)‖^n) 1} ⊆
    BZ.centerDomain K n := by
  intro g hg
  have l := zpow_right_strictAnti₀ (norm_pos_iff.mpr (uniformizer K).ne_zero)
    (norm_uniformizer_lt_one K)
  change _ < _ ∧ _ ≤ _ at hg
  rw [(isUnif_uniformizer K).norm_eq_zpow (MGL.det g).ne_zero] at hg
  exact ⟨l.le_iff_ge.mp (by simpa using hg.2),
    lt_of_lt_of_le (l.lt_iff_gt.mp (by simpa using hg.1)) (le_max_left _ _)⟩

variable [MeasurableSpace K] [BorelSpace K] [HasNonarchAdmissibility] [BZ.TemperedTheory K]

theorem almostL2_nonarch (π : HilbDual (MGL n K)) (h : π.Tempered) : π.AlmostL2 := by
  refine ⟨uniformizer K, norm_uniformizer_lt_one K, Set.range π.rep.smVal,
    π.rep.denseRange_smVal, ?_⟩
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ p hp μ hμ
  have := hμ.haar
  let q := π.rep.sm.innerHom (toCore (𝕜 := ℂ) (E := π.rep.smSub))
    (fun g v w => π.unitary.inner g (π.rep.smVal v) (π.rep.smVal w))
  have a := ((BZ.tempered_iff π.sm_irred μ).mp (π.tempered_nonarch.mp h)).2 p hp y
    (q (π.rep.sm.bar x))
  exact a.mono_set shell_sub

end OAI.NumberTheory.Langlands.HilbDual
