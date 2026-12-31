module

public import OAI.NumberTheory.Langlands.LatticeModifications.Regalia.Sasque
public import OAI.NumberTheory.Langlands.LatticeModifications.Royal
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face.Lip

/-!
# Widening a slim palette preserves the correction price
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Regalia

open Euler XP Lab Supply

variable {ι : Type} [Finite ι] {N : Regalia ι}

lemma Sasque.sheer {F G : Face} {w : (F → ℝ) →ₗ[ℝ] (ι → ℝ)} {u} (h : N.Sasque w u)
    {w' : (G → ℝ) →ₗ[ℝ] (ι → ℝ)} (comm : ∀ x, w' (F.extendTo G x) = w x)
    (surj : Function.Surjective w') :
    ∃ v : ι → G → ℝ, (∀ i, w' (v i) = kronecker i) ∧
      Venue.promote (F.hem G) (N.correction (fun i => duo (u i) 0) (duo 0 (-1))) =
        N.correction (fun i => duo (v i) 0) (duo 0 (-1)) := by
  obtain ⟨v,lift,eq⟩ := h.widen (F.extendTo G) comm surj
  refine ⟨v,lift,?_⟩
  rw [correction, ← symbol_eq_writer,
    Venue.promote_symbol, pushDir_patch, correction, ← symbol_eq_writer]
  · let f : (G → ℝ) →ₗ[ℝ] MvPolynomial (Option G) ℂ :=
      (dir.restrictScalars ℝ).comp (rc.comp (only ℝ))
    simp only [F.hem_vec, Function.comp_def, F.seam_duo, map_zero, patch, form]
    exact congrArg Venue.symbol (congrArg₂ (· - ·) (eq f _) (eq f _))
  · simp [Supply.Face.hem]

end OAI.NumberTheory.Langlands.LatticeModifications.Regalia
