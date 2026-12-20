module
public import OAI.NumberTheory.ShaAV.PV.Regular
import OAI.NumberTheory.ShaAV.Polar.Minor
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import OAI.NumberTheory.ShaAV.Polar.FormsDet

/-! # Openness of rank conditions -/

public section
noncomputable section
set_option autoImplicit false

namespace SAV.PV

open Filter

variable (X : PV) {σ : Type*} {d : ℕ} {x : X}

theorem eventually_linearIndependent {ι : Type*} [Finite ι]
    (p : X → ι → σ → ℂ) (hp : ∀ i t, (fun x => p x i t) ∈ X.forms d)
    (h : LinearIndependent ℂ (p x)) :
    ∀ᶠ y in X.nhds x, LinearIndependent ℂ (p y) := by
  classical
  letI := Fintype.ofFinite ι
  obtain ⟨t, hx⟩ := (Polar.eval_minor_test _).mp h
  have hdet := X.forms_det_mem (d := fun _ => d)
    (fun y => Matrix.of fun i j => p y j (t i)) (fun _ _ => hp _ _)
  exact (X.eventually_ne_zero hdet hx).mono fun _ hy => (Polar.eval_minor_test _).mpr ⟨t, hy⟩

/-- A polynomially moving subspace of a fixed finite-dimensional function space,
full at `x` with specialization lifts, stays full near `x`. -/
theorem eventually_submodule_eq
    (V : Submodule ℂ (σ → ℂ)) [Module.Finite ℂ V]
    (R : X → Submodule ℂ (σ → ℂ)) (le : ∀ y, R y ≤ V)
    (lift : ∀ f ∈ V, ∃ p : X → σ → ℂ,
      (∀ y, p y ∈ R y) ∧ (∀ t, (fun y => p y t) ∈ X.forms d) ∧ p x = f) :
    ∀ᶠ y in X.nhds x, R y = V := by
  let b := Module.finBasis ℂ V
  choose p hp form eval using fun i => lift (b i) (b i).property
  have li : LinearIndependent ℂ (fun i => p i x) := by
    rw [funext eval]
    exact b.linearIndependent.map' V.subtype V.ker_subtype
  refine (X.eventually_linearIndependent (fun y i => p i y) form li).mono ?_
  intro y hy
  have span : Submodule.span ℂ (Set.range (fun i => p i y)) ≤ R y :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hp i y)
  have eq := Submodule.eq_of_le_of_finrank_le (span.trans (le y))
    (by rw [finrank_span_eq_card hy, Fintype.card_fin])
  rw [eq] at span
  exact le_antisymm (le y) span

end SAV.PV
