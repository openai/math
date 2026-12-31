module

public import OAI.NumberTheory.Langlands.HilbRep.Map

/-!
# Equivalence of smooth vector spaces

A continuous linear equivalence intertwining two Hilbert representations induces
an equivalence on smooth vectors. In particular for isometric equivalences.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G]
  {π σ : HilbRep G}

section

variable (e : π ≃L[ℂ] σ) (h : π.Intertwines σ e)

include h

omit [IsMatrixLie G] in
lemma intertwines_cle_symm : σ.Intertwines π e.symm := by
  intro g v
  apply e.injective
  rw [h]; simp

/-- Equivalence induced by an intertwining equivalence. -/
def smoothEquiv : π.Smooth ≃L[ℂ] σ.Smooth :=
  ContinuousLinearEquiv.equivOfInverse' (smoothMap e h)
    (smoothMap e.symm (intertwines_cle_symm e h))
    (ContinuousLinearMap.ext fun _ => Smooth.ext (e.apply_symm_apply _))
    (ContinuousLinearMap.ext fun _ => Smooth.ext (e.symm_apply_apply _))


@[simp]
lemma val_smoothEquiv (v : π.Smooth) : (smoothEquiv e h v : σ) = e v := rfl

@[simp]
lemma val_symm_smoothEquiv (v : σ.Smooth) :
    ((smoothEquiv e h).symm v : π) = e.symm v := rfl

lemma smoothEquiv_sρ (g : G) (v : π.Smooth) :
    smoothEquiv e h (π.sρ g v) = σ.sρ g (smoothEquiv e h v) :=
  Smooth.ext (h g v)

lemma smoothEquiv_symm_sρ (g : G) (v : σ.Smooth) :
    (smoothEquiv e h).symm (σ.sρ g v) = π.sρ g ((smoothEquiv e h).symm v) := by
  apply (smoothEquiv e h).injective
  rw [smoothEquiv_sρ]; simp

end

variable (e : π ≃ₗᵢ[ℂ] σ) (h : π.Intertwines σ e)

include h

/-- Equivalence induced by an intertwining isometric equivalence. -/
def smoothIso : π.Smooth ≃L[ℂ] σ.Smooth :=
  smoothEquiv e.toContinuousLinearEquiv h

@[simp]
lemma val_smoothIso (v : π.Smooth) : (smoothIso e h v : σ) = e v := rfl

@[simp]
lemma val_symm_smoothIso (v : σ.Smooth) :
    ((smoothIso e h).symm v : π) = e.symm v := rfl

lemma smoothIso_sρ (g : G) (v : π.Smooth) :
    smoothIso e h (π.sρ g v) = σ.sρ g (smoothIso e h v) :=
  Smooth.ext (h g v)

lemma smoothIso_symm_sρ (g : G) (v : σ.Smooth) :
    (smoothIso e h).symm (σ.sρ g v) = π.sρ g ((smoothIso e h).symm v) := by
  apply (smoothIso e h).injective
  rw [smoothIso_sρ]; simp

end OAI.NumberTheory.Langlands.HilbRep
