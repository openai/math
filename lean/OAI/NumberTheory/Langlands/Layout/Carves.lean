module

public import OAI.NumberTheory.Langlands.Defect

/-!
# Compatibility of a subobject with a layout
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Layout

variable {C : Ac} [Abel C] (ℓ : Length C ℝ) {X : C} {ι : Type*}

/-- Near a blockwise subobject, transported via the layout. -/
def Carves (L : Layout X ι) (S : Sb X) (ε : ℝ) : Prop :=
  ∃ A, L.split.Stable A ∧ ℓ.sbDist (L.pack.push A) S ≤ ε

variable {ℓ} {L : Layout X ι} {S : Sb X} {ε ε' : ℝ}

theorem Carves.mono (h : L.Carves ℓ S ε) (he : ε ≤ ε') : L.Carves ℓ S ε' := by
  obtain ⟨A, hA, hd⟩ := h
  exact ⟨A, hA, hd.trans he⟩

theorem Carves.map {κ : Type*} (h : L.Carves ℓ S ε) (f : ι → κ) :
    (L.map f).Carves ℓ S ε := by
  obtain ⟨A, hA, hd⟩ := h
  exact ⟨A, hA.map f, hd⟩

end OAI.NumberTheory.Langlands.Layout
