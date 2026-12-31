module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Tune

/-!
# Tune restricted to a pair of petals

Either slot of a `Plaza.Station` may use fewer directions; here we set
up the smaller shapes. We stay incident to the hub rays; allowance
of hub columns at the new face means one can read at arbitrarily high
(supported) width along these columns.

Use the letters `G F` for new faces of the left and right slots
respectively, consistently with Plaza's convention on the wide shape.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Single

set_option autoImplicit false

open Supply ArithmeticShtukas.Choreo

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  {q : Nat.Primes} {l : S.Scope q} {a : S.QuakeShape}

structure Rose (θ : Tune l a) (G F : Face) : Prop where
  left : G ⊆ θ.pair.fx
  right : F ⊆ θ.pair.fy
  left_hub : θ.left.val ∈ G
  right_hub : θ.right.val ∈ F

namespace Rose

variable {θ : Tune l a} {G F : Face} (R : Rose θ G F)

abbrev tune : Tune l a :=
  { θ with
    pair := { θ.pair with fx := G, fy := F }
    left := ⟨_, R.left_hub⟩
    right := ⟨_, R.right_hub⟩ }

theorem sub : R.tune.pair.face ⊆ θ.pair.face := by
  exact Finset.union_subset_union R.left R.right

end Rose
end OAI.NumberTheory.Langlands.LatticeModifications.Single
