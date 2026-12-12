module

public import OAI.NumberTheory.Transcendence.Groups.GLDiagram
public import Mathlib.Basic.Complex.Basic
import OAI.NumberTheory.Transcendence.Groups.GLCompact

/-!
# Finite universal tests in a matrix diagram

Allow the vertices used for finite witnesses to carry additional
displays, independently of how the original vertices were displayed.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Groups.GLDiagram
open Matrix

variable {V : Type*} {d : V → Type} [∀ v, DecidableEq (d v)] [∀ v, Fintype (d v)]
  {K : Type*} [CommRing K] (D : GLDiagram d K) (σ : K →+* ℂ)

variable {α β : Type}

/-- Finite list test. -/
def Test (u : α → V) (P : (∀ i, GL (d (u i)) ℂ) → Prop) : Prop :=
  ∃ l : List (GLRel (fun i ↦ d (u i)) K),
    (∀ r ∈ l, (D.reindex u).required r) ∧
    ∀ g, (∀ r ∈ l, r.Holds σ g) → P g

private def Aux (u : α ⊕ β → V) (v : α → V) (e : u ∘ Sum.inl = v)
    (P : (∀ i, GL (d (v i)) ℂ) → Prop) : Prop :=
  D.Test σ u (fun g ↦ P (e ▸ (fun i ↦ g (Sum.inl i))))

theorem forall_iff_exists_test [Finite α] {W : Type*} (p : W → V) (s : W → Prop)
    (hs : ∀ i, ∃ j, s j ∧ p j = i)
    (t : α → W) (P : (∀ i, GL (d (p (t i))) ℂ) → Prop) :
    (∀ g, D.Holds σ g → P (fun i ↦ g (p (t i)))) ↔
      ∃ n, ∃ w : Fin n → Subtype s,
        (D.reindex p).Test σ (Sum.rec t (fun i ↦ (w i).val))
          (fun g ↦ P (fun i ↦ g (Sum.inl i))) := by
  constructor
  · intro h
    obtain ⟨n, z, hz⟩ := (D.forall_image_iff σ (p ∘ t) P).mp (by
      rintro _ ⟨g, hg, rfl⟩
      exact h g hg)
    choose w hw ew using fun i ↦ hs (z i)
    refine ⟨n, fun i ↦ ⟨w i, hw i⟩, ?_⟩
    have e : p ∘ Sum.elim t w = Sum.elim (p ∘ t) z := by
      funext i; cases i with
      | inl => rfl
      | inr i => exact ew i
    suffices ∀ h, D.Aux σ (p ∘ Sum.elim t w) (p ∘ t) h P from this rfl
    rw [e]
    exact fun _ ↦ hz
  · rintro ⟨n, w, l, hl, h⟩ g hg
    exact h _ (fun r hr ↦ ((hg.reindex p).reindex _).rel (hl r hr))

end OAI.NumberTheory.Transcendence.Groups.GLDiagram
