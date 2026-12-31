module

public import OAI.NumberTheory.Langlands.HeckeChar.HeckeLaw
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Zeta
public import OAI.NumberTheory.Langlands.LFunctionContinuation
import OAI.NumberTheory.Langlands.HeckeChar.EulerGrowth
import OAI.NumberTheory.Langlands.HeckeChar.GlobalNormPow

/-!
# P3 Dedekind corollary and translation of center
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeChar

open Analysis.Langlands

open HeckeLFunctions GlobalLanglandsGroup EulerData Complex

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasPicard K]
    {H : HilbRep (TimeGroup K)}
    {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F} {χ : HeckeChar F}

open scoped Classical in
theorem pure_one (t : ℝ) :
    pure (1 : HeckeChar F) t = if t = 0 then 1 else 0 := by
  have : (1 : HeckeChar F) = normPow F (I*t) ↔ t = 0 := by
    rw [← normPow_zero, normPow_injective.eq_iff, eq_comm]
    simp [I_ne_zero]
  simp [pure, this]

variable (H ι) in
lemma mem_zeta_eigenspace (t : ℝ) (x : H) :
    x ∈ (1 : HeckeChar F).eigenspace H ι t ↔
      ∀ z : ZF K ι, H.ρ (ZF.subtype K ι z) x = timeChar (-t) z.1 • x := by
  simp [eigenspace, pic]

open scoped Classical in
theorem Law.zeta_divisor (h : Law H ι (1 : HeckeChar F)) (s : ℂ) :
    (zeta F).L.ord s =
      signedSpectrum ((1 : HeckeChar F).m H ι) (fun t => if t = 0 then 1 else 0) s +
        zeta.trivialOrder F s := by
  rw [zeta.ord_L, zeta, h.ord, funext pure_one]

/-- General (not necessarily unitary) norm power twist. -/
theorem Law.translate (h : Law H ι χ) (w : ℂ) :
    let ψ := χ * normPow F w
    ψ.euler.HasContinuation ∧
    ψ.euler.L = χ.euler.L.translate w ∧
    ψ.euler.completedCentered =
      MerUnits.const (χ.euler.conductorUnit w)⁻¹ * χ.euler.completedCentered.translate w ∧
    ∀ s, ψ.euler.completedCentered.ord s = signedSpectrum (χ.m H ι) χ.pure (s+w) := by
  dsimp only
  rw [χ.euler_mul_normPow, h.continuation.completedCentered_translate]
  refine ⟨h.continuation.translate _, h.continuation.L_translate _, rfl, ?_⟩
  intro s
  rw [MerUnits.ord_mul, MerUnits.ord_const, MerUnits.ord_translate, zero_add, h.ord_centered]

variable [Picard K] (H ι χ)

lemma eigenspace_translate (u t : ℝ) :
    (χ * normPow F (I*u)).eigenspace H ι t = χ.eigenspace H ι (t+u) := by
  ext x
  apply forall_congr'
  intro z
  rw [neg_add_rev, timeChar_add_apply, ← mul_assoc, ← pic_normPow K ι u]
  rfl

lemma m_translate (u t : ℝ) :
    (χ * normPow F (I*u)).m H ι t = χ.m H ι (t+u) :=
  congrArg (fun X : Submodule ℂ H => Module.finrank ℂ X) (eigenspace_translate ..)

end OAI.NumberTheory.Langlands.HeckeChar
