module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.Basic
import OAI.NumberTheory.Transcendence.Groups.Group.Equations
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Existence of integral models by all relations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J.Model

open Matrix Groups

variable {n : Type} [DecidableEq n] [Fintype n]
variable {s : Set (GL n ℂ)}

lemma exists_integral (hs : ZClosed s) (hr : DefinedOver ℚ s) :
    ∃ G : Model n, G.pts ℂ = s ∧ G.Reduced ∧
      Ideal.span {p | p ∈ G.eqns} = GLRelations ℤ s := by
  classical
  obtain ⟨t,ht⟩ := IsNoetherian.noetherian (GLRelations ℤ s)
  let G : Model n := ⟨t.toList⟩
  have hg : Ideal.span {p | p ∈ G.eqns} = GLRelations ℤ s :=
    calc
      _ = Ideal.span (t : Set _) := by congr 1; ext; simp [G]
      _ = _ := ht
  have he : G.pts ℂ = s := by
    ext x
    rw [hs.mem_iff_isModelPoint hr]
    change _ ↔ GLRelations ℤ s ≤ RingHom.ker (MvPolynomial.aeval (glEntries x))
    rw [← hg, Ideal.span_le]
    rfl
  refine ⟨G, he, ?_, hg⟩
  rw [Reduced, he, ← map_GLRelations_int, ← hg, Ideal.map_span]
  rfl

end OAI.NumberTheory.Transcendence.MumfordTate.J.Model
