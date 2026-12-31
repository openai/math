module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Report

/-!
# The divisor and determinant formulas with exponent dimensions directly
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open EulerData Harmonic Complex

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [Stabilizers K] [FullLocal K]
    {H : Harmonic K}
    {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    {A : HilbRep (ZF K ι)} [FiniteDimensional ℂ A] {hA : A.Unitary}
    (p : Report H A hA)

include p

theorem Report.ord_exponent (s : ℂ) :
    (A.parameter hA).euler.completedCentered.ord s =
      (Module.finrank ℂ ((H.flow 1 (KF K ι) A).exponent s) : ℤ) -
      (Module.finrank ℂ ((H.flow 0 (KF K ι) A).exponent s) : ℤ) -
      (Module.finrank ℂ ((H.flow 2 (KF K ι) A).exponent s) : ℤ) := by
  rw [p.analytic.analytic.ord_centered, ← p.divisor]
  rfl

private abbrev size (H : Harmonic K) (A : HilbRep (ZF K ι)) [FiniteDimensional ℂ A]
    (d : Fin 3) (s : ℂ) :=
  Module.finrank ℂ ((H.flow d (KF K ι) A).exponent s)

omit p [Stabilizers K] [FullLocal K] in
private lemma det_reindex (hA : A.Unitary) (d : Fin 3)
    (e : ℝ ≃ ℝ) {m : ℝ → ℕ} {lam : ℝ → ℂ}
    {D} (h : IsDeterminant m lam D)
    (hl : ∀ t, lam t = weight d + I * e t)
    (hd : ∀ t, (H.flow d (KF K ι) A).lineDim (weight d) (e t) = m t) :
    IsDeterminant (size H A d) id D := by
  have hi : Function.Injective lam := by
    intro t u he
    rw [hl, hl] at he
    apply e.injective
    simpa using congrArg im he
  refine ⟨h.entire, fun s hs => ?_⟩
  obtain ⟨g, a, b, c⟩ := h.regularized s hs
  refine ⟨g, a, fun u hu => ?_, c⟩
  refine (hi.hasSum_iff ?_).mp ?_
  · intro x hx
    have hne : x.re ≠ weight d := by
      intro he
      apply hx
      exact ⟨e.symm x.im, by rw [hl]; apply Complex.ext <;> simp [he]⟩
    have : size H A d x = 0 := by
      rw [size, (H.flow_hasWeight d _ _ hA).finrank_exponent, ite_eq_right hne]
    simp [this]
  · have hc (t) : size H A d (lam t) = m t := by rw [hl]; exact hd t
    simpa only [Function.comp_def, id_eq, hc] using b u hu

theorem Report.determinant_exponent :
    let D := (A.parameter hA).euler
    ∃ det : Fin 3 → MerUnits,
      (∀ d, IsDeterminant
          (fun s => Module.finrank ℂ ((H.flow d (KF K ι) A).exponent s)) id (det d)) ∧
      det 1 / (det 0 * det 2) =
        MerUnits.const D.determinantConstant * D.completedCentered /
          D.conductorFactor.translate (-(1/2)) := by
  obtain ⟨a, b, c, ha, hb, hc, h⟩ := p.analytic.determinantEta.determinant
  refine ⟨![a, b, c], ?_, h⟩
  intro d
  have even (d) (hd : d ≠ 1) (t) :
      (H.flow d (KF K ι) A).lineDim (weight d) ((Equiv.neg ℝ) t) =
        (A.parameter hA).timeMult t := by rw [p.even_dim d hd]; simp
  fin_cases d
  · exact det_reindex hA 0 (.neg ℝ) ha (by simp [weight]) (even _ (by decide))
  · exact det_reindex hA 1 (.refl ℝ) hb (by simp [weight]) (fun _ => rfl)
  · exact det_reindex hA 2 (.neg ℝ) hc (by norm_num [weight, sub_eq_add_neg]) (even _ (by decide))

end OAI.NumberTheory.Langlands.HeckeLFunctions
