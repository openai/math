module

public import OAI.NumberTheory.Langlands.Cyc.Chamber
public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Matin

/-!
# Lift criterion for slot transfer
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot

open CategoryTheory.Langlands

open scoped Ac
open Filter BLine Cyc

variable {p : ℕ} [Fact p.Prime]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [GenericKit.{0}] [LocalCore C] [SemTensor C] [TailTensor C]
variable {V : FB C} {T : ℝ} {d : Diary p C}

local notation "o" => base p 0

/-- A subharmonic comparison function exists for this chamber, with
center and far-side costs controlled one-sidedly for the allowed
responses. The last argument `B` is for low boundaries only. -/
def Runs (g : Glass d V) (W : Sb (win T V))
    (resp : ℤ → (h : ℝ) → Sb (win h V) → Prop) (fee : ℝ)
    {target : Set (K p)} {δ D : ℝ}
    (H : Chamber o target T δ D) (B : ℝ) : Prop :=
  ∃ f, WPSHOn H.openSet f ∧
    g.cost o T W ≤ f o + T * (fee * g.amp) ∧
    ∀ z, pt z ∈ H.openSet →
      let h := H.width (pt z)
      f z ≤ B*h ∧
      ∀ j, T ≤ h → v o ≤ v z → Contact (D * h) z (base p j) →
        ∃ W' : Sb (win h V), resp j h W' ∧ f z ≤ g.cost z h W' + h * (fee * g.amp)

/-- Probe-wise chamber criterion. The chamber collar contact factor can
be taken individually at each probe (and test). -/
def Lift (g : Glass d V) (W : Sb (win T V))
    (resp : ℤ → (h : ℝ) → Sb (win h V) → Prop) (fee : ℝ) : Prop :=
  ∀ᶠ D in atTop, ∃ B, ∀ target δ (H : Chamber o target T δ D),
    Runs g W resp fee H B

variable (p C) in
def SlideAPI : Prop :=
  ∀ {V : FB C} {d : Diary p C} (y : ℤ → Sb (gen C V)), Matin d y →
    ∀ ε > 0, ∀ᶠ T in atTop, ∀ (W : Sb (win T V)) resp fee,
      (∀ g : Glass d V, Lift g W resp fee) →
      ∀ᶠ j in atTop, ∃ h ≥ T, ∃ W' : Sb (win h V), resp j h W' ∧
        gap W (genRed T (y 0)) / T ≤ gap W' (genRed h (y j)) / h + 2*fee + ε

end OAI.NumberTheory.Langlands.LatticeModifications.Slot
