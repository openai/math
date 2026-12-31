module

public import OAI.NumberTheory.Langlands.Layout.Stitch
public import OAI.NumberTheory.Langlands.Layout.Align

/-!
# Operations on stitching relations
-/

public section

namespace OAI.NumberTheory.Langlands.Layout

variable {C : Ac} [Abel C] {ℓ : Length C ℝ} {X Y : C} {ι κ : Type*}
variable {L : Layout X ι} {M : Layout X κ} {ε ε' : ℝ} {R S : ι → κ → Prop}

theorem Stitch.mono (h : L.Stitch ℓ M R ε) (he : ε ≤ ε') : L.Stitch ℓ M R ε' := by
  obtain ⟨E, hE, a, b, N, r, defect, left, right⟩ := h
  exact ⟨E, hE, a, b, N, r, defect.trans he, left.mono he, right.mono he⟩

theorem Stitch.imp (h : L.Stitch ℓ M R ε) (hS : ∀ i j, R i j → S i j) : L.Stitch ℓ M S ε := by
  obtain ⟨E, hE, a, b, N, r, hr⟩ := h
  exact ⟨E, hE, a, b, N, fun i => hS _ _ (r i), hr⟩

theorem Stitch.flip (h : L.Stitch ℓ M R ε) : M.Stitch ℓ L (fun j i => R i j) ε := by
  obtain ⟨E, hE, a, b, N, r, defect, left, right⟩ := h
  exact ⟨E, hE, b, a, N, r, defect, right, left⟩

theorem Stitch.map {ι' κ' : Type*} {S : ι' → κ' → Prop}
    (h : L.Stitch ℓ M R ε) (f : ι → ι') (g : κ → κ') (hS : ∀ i j, R i j → S (f i) (g j)) :
    (L.map f).Stitch ℓ (M.map g) S ε := by
  obtain ⟨E, hE, a, b, N, r, defect, left, right⟩ := h
  exact ⟨E, hE, f ∘ a, g ∘ b, N, fun i => hS _ _ (r i), defect, left.map _, right.map _⟩

/-- On specified edges. -/
theorem Stitch.on {σ : Type*} (h : L.Stitch ℓ M R ε) (f : σ → ι) (g : σ → κ)
    (hall : ∀ i j, R i j → ∃ t, f t = i ∧ g t = j) :
    ∃ N : Layout X σ, N.defect ℓ ≤ ε ∧ N.Refines ℓ L f ε ∧ N.Refines ℓ M g ε := by
  obtain ⟨E, hE, a, b, N, r, defect, left, right⟩ := h
  have hall' (e) := hall _ _ (r e)
  let u e := (hall' e).choose
  have ha : f ∘ u = a := funext fun i => (hall' i).choose_spec.1
  have hb : g ∘ u = b := funext fun i => (hall' i).choose_spec.2
  rw [← ha] at left
  rw [← hb] at right
  exact ⟨N.map u, defect, left, right⟩

end OAI.NumberTheory.Langlands.Layout
