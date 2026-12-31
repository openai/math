module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Rotor

/-! ## Single-cut wheels -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

/-- This wheel moves a suffix `v` to the front of the prefix `u`. Includes
leaving the profile stationary, with `v=[]`. -/
structure Profile.Wheel.Ahead {n : ℕ} {E : Type} {P : Profile n E} {θ : Equiv.Perm E}
    (r : P.Wheel θ) (u v : List (Step n E)) : Prop where
  src : P.word = u ++ v
  dst : r.word = v.map (·.map θ) ++ u
  shift (i : P.Leg) :
    if i.val < u.length then (r.e i).val = v.length + i.val ∧ r.k i = 0
    else (r.e i).val = i.val - u.length ∧ r.k i = 1

namespace Wall

/-- Every wheel moves some suffix to the front. -/
def Shape.Rotor.Short {R : Roster} {S : Shape R} (r : S.Rotor) : Prop :=
  ∀ i, ∃ u v, (r.wheel i).Ahead u v

end Wall
end OAI.NumberTheory.Langlands.LatticeModifications
