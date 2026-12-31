module

public import OAI.NumberTheory.Langlands.MGL.LocalDecay
public import OAI.NumberTheory.Langlands.AddCharacter.Whittaker
public import OAI.NumberTheory.Langlands.MGL.AdelicBasic

/-!
# Good global Whittaker functions

A growth condition implying convergence of Whittaker series on the adelic group.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.MGL

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" => MGL n (Adele F)

def ratiosGlobal (a : Fin n → Idele F) : ℝ :=
  ∏ᶠ v : Place F, ratios (fun i => a i v)

def diagWeightGlobal (a : Fin n → Idele F) : ℝ :=
  ∏ᶠ v : Place F, diagWeight (fun i => a i v)

def GlobalDecayEstimate (W : G → ℂ) (d J : ℕ) (C : ℝ) : Prop :=
  ∀ (a : Fin n → Idele F) (k : adelK n F),
    ‖W (diag a * k.val)‖ * ratiosGlobal a ^ J ≤ C * diagWeightGlobal a ^ d

def GlobalDecay (W : G → ℂ) : Prop :=
  ∃ d, ∀ J, ∃ C, 0 < C ∧ GlobalDecayEstimate W d J C

/-- The growth condition. That ψ is nontrivial but trivial on F is a separate hypothesis. -/
structure IsGoodWhittaker (ψ : AddCharacter (Adele F)) (W : G → ℂ) : Prop where
  continuous : Continuous W
  whittaker : ψ.IsWhittaker W
  decay : GlobalDecay W

end OAI.NumberTheory.Langlands.MGL
