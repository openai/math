module

public import OAI.NumberTheory.Langlands.LatticeModifications.Step.StepIndex
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {n : ℕ} {E E' : Type} (u v : List (Step n E)) (s : Step n E)

/-- Sum of Grassmannian dimensions of steps. -/
def wordDim : ℕ := (u.map Step.dim).sum

@[simp] lemma wordDim_nil : wordDim ([] : List (Step n E)) = 0 := rfl
@[simp] lemma wordDim_cons : wordDim (s::u) = s.dim + wordDim u := rfl

@[simp]
lemma wordDim_append : wordDim (u ++ v) = wordDim u + wordDim v := by
  simp [wordDim]

@[simp]
lemma wordDim_map (f : E → E') : wordDim (u.map (Step.map f)) = wordDim u := by
  simp [wordDim, Function.comp_def]

@[simp]
lemma wordDim_dual : wordDim (Step.dual u) = wordDim u := by
  simp [wordDim, Step.dual, Function.comp_def]

lemma wordDim_eq_sum : wordDim u = ∑ j, (u.get j).dim := by
  rw [← List.sum_ofFn, wordDim]
  exact congrArg _ <| calc
    _ = (List.ofFn u.get).map Step.dim := by rw [List.ofFn_get]
    _ = _ := List.map_ofFn

end OAI.NumberTheory.Langlands.LatticeModifications
