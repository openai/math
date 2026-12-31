module

public import OAI.NumberTheory.Langlands.AdeleBasic
public import OAI.NumberTheory.Langlands.PlacesGalois
public import OAI.NumberTheory.Langlands.LocalArtin

/-!
# Global Artin map (arithmetic)

Data definition. See `GlobalReciprocity`.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open GroupTheory.Langlands

variable (F : Type) [Field F] [NumberField F]

@[expose] def IsArtGlobal (φ : IdeleClass F →ₜ* TopAb (AbsGal F)) : Prop :=
  ∀ (v : Place F) (f : ClosureHom F v.Comp), f.base = algebraMap F v.Comp →
    ∀ x : v.Compˣ, φ (IdeleClass.single v x) = TopAb.map f.galMap (artLocal _ x)

open Classical in
/-- Global reciprocity map in arithmetic convention. -/
def artGlobal : IdeleClass F →ₜ* TopAb (AbsGal F) :=
  if h : ∃ φ, IsArtGlobal F φ then h.choose else 1

theorem isArtGlobal_choice (h : ∃ φ, IsArtGlobal F φ) : IsArtGlobal F (artGlobal F) := by
  rw [artGlobal, dite_eq_left h]
  exact h.choose_spec

end OAI.NumberTheory.Langlands
