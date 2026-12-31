module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Balanced
public import Mathlib.Data.Fintype.Prod

/-!
# The incidence square (by families of subobjects)

MS: e.g., gn:thm:graph (ii). We do not need
to change the ambient object. Edge and vertex subobjects themselves
are genuine; any incidence cost here is confined to the rank estimates.

One may pass to a common small quotient to obtain bounds on lengths
of vertex objects just as for edges. More economically in some cases
we'll produce layouts representing the families.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Function

variable {L : Type*} [Lattice L] [BoundedOrder L]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

structure Square (r : L → ℝ) (V : ι → L) (m : ι → ℝ) (U : κ → L) (n : κ → ℝ)
    (E : ι → κ → L) (w : ι → κ → ℝ) (ε : ℝ) : Prop where
  left : Balanced r V m ε
  right : Balanced r U n ε
  edges : Balanced r (uncurry E) (uncurry w) ε
  capped (i j) : r (E i j) ≤ w i j
  le_left (i j) : E i j ≤ V i
  le_right (i j) : E i j ≤ U j

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
