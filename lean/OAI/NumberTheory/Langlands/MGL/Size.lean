module

public import OAI.NumberTheory.Langlands.MGL.LocalDefs

/-!
# Operator size

We use the operator norm (for row vectors with sup / Euclidean norm, as in
`rowSize`). In particular, the resulting height on GL is exactly submultiplicative,
and bi-invariant under maximal compact.
-/

@[expose] public section

noncomputable section

open Matrix

namespace OAI.NumberTheory.Langlands.MGL

variable {n : ℕ} {K : Type} [NontriviallyNormedField K]

/-- Operator norm on row vectors. -/
def opSize (A : Matrix (Fin n) (Fin n) K) : ℝ :=
  ⨆ x : Fin n → K, rowSize (x ᵥ* A) / rowSize x

/-- Two-sided size of an invertible matrix. -/
def groupSize (g : MGL n K) : ℝ :=
  max 1 (max (opSize g.val) (opSize g⁻¹.val))

lemma one_le_groupSize (g : MGL n K) : 1 ≤ groupSize g :=
  le_max_left _ _

@[simp]
lemma groupSize_inv (g : MGL n K) : groupSize g⁻¹ = groupSize g := by
  rw [groupSize, groupSize, inv_inv, max_comm (opSize _)]

lemma groupSize_of_mem_maxK {g : MGL n K} (h : g ∈ maxK n K) :
    groupSize g = 1 := by
  have le (k : MGL n K) (hk : k ∈ maxK n K) : opSize k.val ≤ 1 :=
    ciSup_le fun x ↦ by
      rw [mem_maxK.mp hk]
      by_cases hx : rowSize x = 0
      · simp [hx]
      rw [div_self hx]
  exact max_eq_left (max_le (le g h) (le _ ((maxK n K).inv_mem h)))

end OAI.NumberTheory.Langlands.MGL
