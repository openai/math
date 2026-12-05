module

public import OAI.Yamabe.Localization.GeometricInequalities

namespace OAI

/-!
# Monotonicity of the intrinsic hypotheses
-/

set_option autoImplicit false

public section

namespace Yamabe.Localization.HybridGeometry

open Manifolds Monopole MeasureTheory Set
open scoped Yamabe.NormedInstances

venues X E
variable {b : HybridGeometry X} {ν C C' ε e e' : ℝ} {d r : X → ℝ}

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel
    X ⊤] in
theorem FullyCalibrated.strong (h : b.FullyCalibrated ν C ε e) : b.GeometricEstimates ν C ε e :=
    ⟨0, h.strong_zero⟩

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel
    X ⊤] in
theorem VanishingTransitionMarker.strong (h : b.VanishingTransitionMarker ν C ε e) :
    b.GeometricEstimates ν C ε e := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d, 0, hd⟩

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem ControlledAt.mono {x : X} {d r : ℝ} (h : b.ControlledAt ν C x d r)
    (hC : C ≤ C') (hd : 0 ≤ d) : b.ControlledAt ν C' x d r := by
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, h'.trans (mul_le_mul_of_nonneg_right hC hd)⟩

section

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel
    X ⊤]

theorem CutoffControl.mono (h : b.CutoffControl ν C d r) (hC : C ≤ C') : b.CutoffControl ν C' d r :=
  { inside := h.inside
    d_nonneg := h.d_nonneg
    d_integrable := h.d_integrable
    r_mem := h.r_mem
    r_measurable := h.r_measurable
    clear x hx := (h.clear x hx).mono hC (h.d_nonneg x) }

theorem CutoffEstimates.mono (h : b.CutoffEstimates ν C ε e d r)
    (hC : C ≤ C') (he : e ≤ e') (hε : 0 ≤ ε) : b.CutoffEstimates ν C' ε e' d r :=
  { toCutoffControl := h.toCutoffControl.mono hC
    mass_lo := h.mass_lo
    mass_hi := h.mass_hi.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right he hε))
    errorBound := h.errorBound.trans (mul_le_mul_of_nonneg_right he hε)
    transitionEstimate := h.transitionEstimate.mono (div_le_div_of_nonneg_right he hε)
    signInequality := h.signInequality.mono hC le_rfl }

theorem GeometricEstimates.mono (h : b.GeometricEstimates ν C ε e)
    (hC : C ≤ C') (he : e ≤ e') (hε : 0 ≤ ε) : b.GeometricEstimates ν C' ε e' := by
  obtain ⟨d, r, h⟩ := h
  exact ⟨d, r, h.mono hC he hε⟩

theorem VanishingTransitionMarker.mono (h : b.VanishingTransitionMarker ν C ε e)
    (hC : C ≤ C') (he : e ≤ e') (hε : 0 ≤ ε) : b.VanishingTransitionMarker ν C' ε e' := by
  obtain ⟨d, h⟩ := h
  exact ⟨d, h.mono hC he hε⟩

theorem FullyCalibrated.mono (h : b.FullyCalibrated ν C ε e)
    (hC : C ≤ C') (he : e ≤ e') (hε : 0 ≤ ε) : b.FullyCalibrated ν C' ε e' := by
  obtain ⟨r, hr⟩ := h.strong_zero
  exact ⟨h.σ, h.vol, r, hr.mono hC he hε⟩

end

end Yamabe.Localization.HybridGeometry

end

end OAI
