module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Desc
public import OAI.NumberTheory.Langlands.AssemblyDefs
import OAI.NumberTheory.Langlands.PayProof
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Applause
import OAI.NumberTheory.Langlands.CatClimb
import OAI.NumberTheory.Langlands.ULPlan.Complete

/-!
# Casting back a cropped wire
-/

@[expose] public noncomputable section



namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Wage

open PIT Supply
open scoped Ac

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {M : Machine I} [Serre.Available.{0}] {Z : Type} [GeneralizedBooleanAlgebra Z]
  {U : UFrame I} {p : Lamps M} {w : Wage U p Z}
  {q : Qty} {b : ℚ} {a : Batch M.N} {V V' : (bowl U p).C}
  {u : Mor V (meal U p a)}

omit [GeneralizedBooleanAlgebra Z] in
lemma fits (m : u.Monic) (h : u.range = w.cut q b a) :
    ∃ i : IsoA (w.cropped q b a).obj V,
      i.hom ≫ₐ u = (w.cropped q b a).insert := by
  have eq := (w.cropped_range q b a).trans h.symm
  exact ⟨(w.cropped_mono q b a).iso m eq, by simp⟩

lemma recast [U.CI] {r} {Ω : Z} (h : w.Amount r q b a 1)
    {k : Z → Sb V} {d : Z → ℝ} {c : Z → Mor V V'}
    (cuts : ∀ z, k z = u.pull (w.recipe.k q a z))
    (rate : d = r.earn q b)
    (i : IsoA (w.cropped q b a).obj V)
    (ins : i.hom ≫ₐ u = (w.cropped q b a).insert)
    (j : IsoA V' (w.earns Ω q b a))
    (sq : ∀ z, i.hom ≫ₐ c z ≫ₐ j.hom = w.cash Ω q b a z) :
    Assembly Ω k d c := by
  have asm := h.assembly (U.ranked_climb _) Ω
  have pat : (fun z => 1 * r.earn q b z) = d := by rw [rate]; simp
  rw [pat] at asm
  refine Pair.recast_assembly_of asm i.symm j.symm (fun z => ?_) (fun z => ?_)
  · rw [cuts,kernel,← Mor.seq_pull,← ins]
    simp
  · rw [← sq, Mor.seq_assoc, Mor.seq_assoc]
    simp
end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Wage
