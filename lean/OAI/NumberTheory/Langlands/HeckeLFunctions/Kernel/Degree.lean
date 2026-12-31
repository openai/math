module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Trace
import OAI.NumberTheory.Langlands.Schatten.TCIdeal
import OAI.NumberTheory.Langlands.Schatten.Trace

/-!
# Trace identification, by grades

Paper 3 §9 without extra ambient data.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel

open Schatten PTensor

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

local notation "W" => F ⊗π[ℂ] E

theorem degree_equiv (L : F →L[ℂ] E →L[ℂ] ℂ) (h : Function.Bijective L) (d : ℕ) :
    ∃ (e : W ≃L[ℂ] TC ℂ E E)
      (A : W →L[ℂ] E →L[ℂ] E)
      (D : W →L[ℂ] ℂ)
      (C : W →L[ℂ] W →L[ℂ] W),
      (∀ t, (e t).val = A t) ∧
      (∀ y x a, A (y ⊗πₜ[ℂ] x) a = L y a • x) ∧
      (∀ y x, D (y ⊗πₜ[ℂ] x) = (-1)^d * L y x) ∧
      (∀ t, D t = (-1)^d * trace (A t)) ∧
      (∀ y x y' x', C (y ⊗πₜ[ℂ] x) (y' ⊗πₜ[ℂ] x') = L y' x • (y ⊗πₜ[ℂ] x')) ∧
      (∀ s t, A (C s t) = (A t).comp (A s)) := by
  obtain ⟨e, he, he'⟩ := kernel_equiv L h
  let A := TC.valL ℂ E E ∘L e.toContinuousLinearMap
  have ha (y : F) (x a : E) : A (y ⊗πₜ[ℂ] x) a = L y a • x := he y x a
  let C := (TC.precomp ℂ E E E).bilinearComp A e.toContinuousLinearMap
  let J := e.symm.toContinuousLinearMap
  let B := (ContinuousLinearMap.compL ℂ (W) _ _ J) ∘L C
  have hc (s t : W) : A (B s t) = (A t).comp (A s) := by
    change (e (e.symm _)).val = _
    rw [e.apply_symm_apply]; rfl
  let D := ((-1:ℂ)^d) • (TC.trace ℂ E ∘L e.toContinuousLinearMap)
  have hd (t : W) : D t = (-1)^d * trace (A t) := congrArg ((-1:ℂ)^d * ·) (TC.trace_val (e t)).symm
  refine ⟨e, A, D, B, fun _ => rfl, ha, ?_, hd, ?_, hc⟩
  · exact fun y x => (hd _).trans (congrArg ((-1:ℂ)^d * ·) (he' y x))
  intro y x y' x'
  have ia : Function.Injective A := fun _ _ hs => e.injective (StrongerNorm.Space.ext hs)
  apply ia
  rw [hc, map_smul]
  ext a
  rw [ContinuousLinearMap.comp_apply, ha y x, map_smul, ha, smul_apply, ha, smul_comm]

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel
