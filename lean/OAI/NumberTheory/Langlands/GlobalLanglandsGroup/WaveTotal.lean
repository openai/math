module

public import OAI.NumberTheory.Langlands.AddCharacter.GlobalFourier
public import OAI.NumberTheory.Langlands.PureSB
public import OAI.NumberTheory.Langlands.MGL.Decay
public import OAI.NumberTheory.Langlands.MGL.Theta
public import OAI.NumberTheory.Langlands.RS.Integral
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.WaveGeneral

/-!
# Wave theorem

The statement `WaveTotal` contains the result of the Dirichlet-type wave argument
*before* spectral transfer.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open Filter MGL Topology
open scoped ENNReal

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" => MGL n (Adele F)

/-- Input to the wave theorem. -/
structure WaveInput (ψ : AddCharacter (Adele F)) (W : G → ℂ) : Prop where
  global : ψ.IsGlobal
  good : IsGoodWhittaker ψ W
  ne : W 1 ≠ 0
  central (z : Idele F) : ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ g, W (scalar (Fin n) z * g) = c * W g

/-- Row test with vanishing at zero at specified finite places. -/
structure WaveRow (n : ℕ) (S : Finset (FinPlace F)) where
  Φ (v : Place F) : (Fin n → v.Comp) → ℂ
  sb : IsPureSB Φ
  vanishes (v : FinPlace F) : v ∈ S → Φ v =ᶠ[𝓝 0] 0

/-- Theta as a wave, parameterized by log determinant norm. -/
def wave (W : G → ℂ) (Φ : (Fin n → Adele F) → ℂ) (t : ℝ) (h : G) : ℂ :=
  theta W Φ (split n F (.ofAdd t) * centered h)

variable {S : Finset (FinPlace F)}

def WaveRow.a (r : WaveRow n S) (W : G → ℂ) : ℝ → G → ℂ :=
  wave W (Adele.tensor r.Φ)

def WaveRow.a' (r : WaveRow n S) (ψ : AddCharacter (Adele F)) (W : G → ℂ) : ℝ → G → ℂ :=
  wave (RS.tilde W) (ψ.fourierGlobalVec (Adele.tensor r.Φ))

variable (F n)

/-- No uniform total energy comparison (in positive rank). -/
def WaveTotal : Prop :=
  ∀ {ψ : AddCharacter (Adele F)} {W : G → ℂ}, WaveInput ψ W →
    ∀ S : Finset (FinPlace F), ∀ᶠ b : ℝ in atTop, ∀ C : ℝ≥0∞, C ≠ ⊤ →
      ∃ r : WaveRow n S, IsWave (r.a W) ∧ IsWave (r.a' ψ W) ∧
        MassGap (r.a W) (r.a' ψ W) (1 - 2*b) (1 + 2*b) C

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
