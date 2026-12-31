module

public import OAI.GroupTheory.Langlands.LeftActionCosets
public import OAI.NumberTheory.Langlands.MGL.AdelicBasic
public import OAI.NumberTheory.Langlands.Parabolic

/-!
# Series over N(F)\GL(n,F)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.MGL

open GroupTheory.Langlands

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" => MGL n (Adele F)
local notation "Γ" => (MGL n F ⧸ unip n F)

/-- Sum of left translates over N(F)\GL(n,F) (for a seed left invariant by N(F)). -/
def nSeries (f : G → ℂ) (g : G) : ℂ :=
  ∑' γ : Γ, f (rat (leftOut γ) * g)

/-- Sum of absolute values. -/
def nSeriesAbs (f : G → ℂ) (g : G) : ℝ :=
  ∑' γ : Γ, ‖f (rat (leftOut γ) * g)‖

/-- Whittaker series with row test. -/
abbrev theta (W : G → ℂ) (Φ : (Fin n → Adele F) → ℂ) : G → ℂ :=
  nSeries (fun g => W g * Φ (lastRow g))

/-- Sum of absolute values in the Whittaker series with row test. -/
abbrev thetaAbs (W : G → ℂ) (Φ : (Fin n → Adele F) → ℂ) : G → ℝ :=
  nSeriesAbs (fun g => W g * Φ (lastRow g))

open Classical in
/-- Mirabolic series, without row weight. -/
def mirabolicW (W : G → ℂ) (g : G) : ℂ :=
  ∑' γ : Γ, if leftOut γ ∈ mirab n F then W (rat (leftOut γ) * g) else 0

end OAI.NumberTheory.Langlands.MGL
