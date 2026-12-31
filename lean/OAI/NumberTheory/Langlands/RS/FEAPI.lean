module

public import OAI.NumberTheory.Langlands.RS.Moderate
public import OAI.NumberTheory.Langlands.MGL.Decay
public import OAI.NumberTheory.Langlands.MGL.WhittakerCoeff
public import OAI.NumberTheory.Langlands.AutDefs
public import OAI.NumberTheory.Langlands.GlobalCharacter
public import OAI.NumberTheory.Langlands.PureSB
public import OAI.NumberTheory.Langlands.AddCharacter.LocalFourier
public import OAI.NumberTheory.Langlands.RS.IntegralFE

/-!
# Global Rankin–Selberg integral FE (equal and adjacent ranks): interface

Adelic quotient integrals before factoring by places. No Euler products
and no local L-factor denominators. The second form may be of moderate
growth; this allows padding with convergent Eisenstein series.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.RS

open _root_.MeasureTheory Filter Topology MGL

variable {F : Type} [Field F] [NumberField F]

/-- The pairing which controls polar parts. Zero in adjacent ranks. -/
def residuePair {m : ℕ} (b : Balanced)
    (f : MGL (b.rank m) (Adele F) → ℂ) (φ : MGL m (Adele F) → ℂ) : ℂ :=
  match b with
  | .equal => ∫ g, f (centered g) * φ (centered g) ∂(autoMeasure m F)
  | .adj => 0

variable (F)

/-- Global FE with exact pole description. -/
class HaveGlobalFE : Prop where
  poles {m : ℕ} (hm : 0 < m) (b : Balanced)
      {ψ : AddCharacter (Adele F)} (hψ : ψ.IsGlobal)
      {f : MGL (b.rank m) (Adele F) → ℂ} {φ : MGL m (Adele F) → ℂ}
      (hc : Continuous f) (hr : ∀ γ g, f (rat γ * g) = f g) (hf : IsCuspidal f)
      (hw : IsGoodWhittaker ψ (whittakerCoeff ψ f)) (hφ : IsModerate φ)
      {c d : ℂ} (he : SplitEigen c f) (he' : SplitEigen d φ)
      {Φ : (v : Place F) → (Fin m → v.Comp) → ℂ} (hΦ : IsPureSB Φ) :
    ∃ I : Mer,
      IsFEPair b (unipAdelQ m F) (whittakerCoeff ψ f) (whittakerCoeff ψ⁻¹ φ)
        (Adele.tensor Φ) (Adele.tensor (fun v => (ψ.loc v).fourierVec (Φ v))) 1 I ∧
      (∀ s, -1 ≤ meromorphicOrderAt I s) ∧
      ∀ s, I ∉ Mer.Reg s ↔ residuePair b f φ ≠ 0 ∧
        ((s = -(c+d) ∧ Adele.tensor Φ 0 ≠ 0) ∨
         (s = 1-(c+d) ∧ Adele.tensor (fun v => (ψ.loc v).fourierVec (Φ v)) 0 ≠ 0))

variable {F} [self : HaveGlobalFE F]

theorem HaveGlobalFE.fe {m : ℕ} (hm : 0 < m) (b : Balanced)
    {ψ : AddCharacter (Adele F)} (hψ : ψ.IsGlobal)
    {f : MGL (b.rank m) (Adele F) → ℂ} {φ : MGL m (Adele F) → ℂ}
    (hc : Continuous f) (hr : ∀ γ g, f (rat γ * g) = f g) (hf : IsCuspidal f)
    (hw : IsGoodWhittaker ψ (whittakerCoeff ψ f)) (hφ : IsModerate φ)
    {c d : ℂ} (he : SplitEigen c f) (he' : SplitEigen d φ)
    {Φ : (v : Place F) → (Fin m → v.Comp) → ℂ} (hΦ : IsPureSB Φ) :
  ∃ I : Mer,
    IsFEPair b (unipAdelQ m F) (whittakerCoeff ψ f) (whittakerCoeff ψ⁻¹ φ)
      (Adele.tensor Φ) (Adele.tensor (fun v => (ψ.loc v).fourierVec (Φ v))) 1 I ∧
    (∀ s, -1 ≤ meromorphicOrderAt I s) ∧
    ∀ s, s ≠ -(c+d) → s ≠ 1-(c+d) → I ∈ Mer.Reg s := by
  obtain ⟨I, hI, simpoles, poles⟩ := HaveGlobalFE.poles hm b hψ hc hr hf hw hφ he he' hΦ
  refine ⟨I, hI, simpoles, fun s hs hs' => ?_⟩
  by_contra h
  exact ((poles s).mp h).2.elim (fun q => hs q.1) (fun q => hs' q.1)

end OAI.NumberTheory.Langlands.RS
