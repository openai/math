module

public import OAI.NumberTheory.Langlands.EulerData.Critical
public import OAI.NumberTheory.Langlands.GlobalTateAPI
import OAI.NumberTheory.Langlands.HeckeChar.EulerGrowth
import OAI.NumberTheory.Langlands.LFunctionContinuation

/-!
# Paper 3, Theorem 1.1 as an explicit statement

The law for the full divisor and eigenspace dimensions is separate (`HeckeLaw`).
Here we isolate analytic continuation and the location of zeros in the open strip.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeChar

open Langlands

open Langlands.LocalFld Langlands.EulerData
open scoped Classical

/-- Paper 3, Theorem 1.1 for χ. Also specify the Euler product, continuation
and analyticity in the strip. -/
structure OpenStrip {F : Type} [Field F] [NumberField F] (χ : HeckeChar F) : Prop where
  hasProd (s : ℂ) (hs : 1 < s.re) :
    HasProd (fun v : FinPlace F =>
      let η := χ.localComponent v
      if η.Unramified then
        (1 - (η (uniformizer v.Comp) : ℂ) * (v.q : ℂ) ^ (-s))⁻¹
      else 1) (χ.euler.L s)
  meromorphic : Meromorphic χ.euler.L
  analytic : AnalyticOnNhd ℂ χ.euler.L {s | 0 < s.re ∧ s.re < 1}
  zeros (s : ℂ) : 0 < s.re → s.re < 1 → χ.euler.L s = 0 → s.re = 1 / 2

variable {F : Type} [Field F] [NumberField F] {χ : HeckeChar F}

theorem OpenStrip.of_GRH (hχ : χ.IsUnitary) (h : χ.euler.GRH)
    (ha : AnalyticOnNhd ℂ χ.euler.L {s | 0 < s.re ∧ s.re < 1}) :
    OpenStrip χ where
  hasProd s hs := by
    convert h.continuation.hasProd (χ.tempered hχ).growth (by simpa using hs) using 1
    ext v
    dsimp only
    rw [localFinite_apply, euler_roots, LocalChar.roots]
    split <;> simp
  meromorphic := χ.euler.L.meromorphic
  analytic := ha
  zeros s hs hs' hz := by
    apply h.zero_L (χ.tempered hχ) hs
    refine lt_of_le_of_ne ?_ ?_
    · exact (MerUnits.ord_nonneg_iff _ _).mpr (ha _ ⟨hs, hs'⟩)
    · exact fun he => (MerUnits.ord_eq_zero_iff _ _).mp he.symm hz

theorem OpenStrip.of_analyticLaw {m b} (hχ : χ.IsUnitary)
    (h : χ.euler.AnalyticLaw (signedSpectrum m b)) :
    OpenStrip χ :=
  of_GRH hχ h.grh (h.strip_analytic (χ.tempered hχ))

theorem OpenStrip.of_tate_GRH [GlobalTate] (hχ : χ.IsUnitary) (h : χ.euler.GRH) :
    OpenStrip χ := by
  apply of_GRH hχ h
  rintro s ⟨-,hs⟩
  rw [← MerUnits.ord_nonneg_iff, ← not_lt, GlobalTate.ord_L_negative]
  exact fun he => by
    rw [he, isUnitary_normPow, Complex.sub_re, Complex.one_re] at hχ
    linarith


end OAI.NumberTheory.Langlands.HeckeChar
