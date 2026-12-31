module

public import OAI.NumberTheory.Langlands.Tower.Basic
public import OAI.NumberTheory.Langlands.TiltOfCp

/-!
# Analyticity predicates for the tilt
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tower

variable {p : ℕ} [Fact p.Prime] {S : Set (Cp p)}

local notation "F" => Tilt p (Cp p)

variable (T : Tower (Cp p) S)

/-- Analytic function into the tilt. -/
def TiltFn (f : T.X → F) : Prop :=
  ∀ n, (fun x => (f x).val n) ∈ T.R

/-- Analytic function into Ainf. -/
def AinfFn (f : T.X → AinfC p) : Prop :=
  ∀ n, T.TiltFn (fun x => ((f x).coeff n).val)

end OAI.NumberTheory.Langlands.Tower
