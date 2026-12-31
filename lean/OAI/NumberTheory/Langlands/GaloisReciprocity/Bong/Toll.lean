module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bong.Decay
public import OAI.NumberTheory.Langlands.PNT.Spectrum
public import OAI.NumberTheory.Langlands.HeckeLFunctions.EnoughSpectra

/-! # Passing from spectral to prime information -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Bong

open HeckeLFunctions

open PNT _root_.Filter

open EulerData

variable {F : Type} [Field F] [NumberField F]

def Toll (D : EulerData F) (b : ℝ → ℕ) : Prop :=
  D.Tempered ∧ ∃ m, D.AnalyticLaw (signedSpectrum m b)

lemma toll [EnoughSpectra] {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid]
    {e : ClosureHom ℚ F} (E : URep.Class (ZF T.K e)) :
    Toll E.euler E.timeMult := by
  obtain ⟨m, hm⟩ := HasSpectra.spectrum E
  have ht := EulerBounds.tempered E
  exact ⟨ht, m, EnoughSpectra.analytic ht hm⟩

/-- Unconditional statements plus fixed-scale estimates in the case of no poles
on the boundary except possibly 1. -/
structure AtOne (D : EulerData F) : Prop where
  tempered : D.Tempered
  continuation : D.HasContinuation
  compare : D.completedCentered.ord = D.completed.ord
  at_one : D.completed.ord 1 ≤ 0
  prime (n : ℕ) (hn : D.completed.ord 1 = -n)
    (hp : ∀ s : ℂ, s.re = 1 → s ≠ 1 → 0 ≤ D.completed.ord s)
    {w} (hw : w =ᶠ[cofinite] primeCoeff D) : Estimates (ideals F) w (n : ℂ)

variable [EulerPNT] {D : EulerData F} {b : ℝ → ℕ}

lemma Toll.sharp (h : Toll D b) (hb : ∀ t, t ≠ 0 → b t = 0) :
    HasSharpPNT (ideals F) (primeCoeff D) (b 0 : ℂ) :=
  sharp_of_analyticLaw h.1 h.2.choose_spec hb


lemma Toll.atOne (h : Toll D b) : AtOne D := by
  obtain ⟨m, hm⟩ := h.2
  have ord (t : ℝ) : D.completed.ord ⟨1,-t⟩ = -b t := by
    rw [hm.ord]
    norm_num [signedSpectrum]
  have at1 : D.completed.ord 1 = -b 0 := by
    rw [show (1 : ℂ) = ⟨1,-0⟩ by apply Complex.ext <;> simp, ord]
  refine ⟨h.1, hm.continuation, hm.ord_centered.trans hm.ord.symm, by omega, ?_⟩
  intro n hn hp w hw
  rw [show n = b 0 by omega]
  refine estimates ((h.sharp ?_).congr_cofinite hw)
  intro t ht
  have ne : (⟨1,-t⟩ : ℂ) ≠ 1 := by
    intro e
    exact ht (by simpa using congrArg Complex.im e)
  have pos := hp _ rfl ne
  rw [ord] at pos
  omega

end OAI.NumberTheory.Langlands.GaloisReciprocity.Bong

