module

public import OAI.NumberTheory.Langlands.Shares
public import OAI.NumberTheory.Langlands.BTDefs

/-!
# Two-part Jensen comparisons

A transfer with weighted terminal samples and a single outer point.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Rack

variable {X : Type*} [Lattice X] [Ranked X] [BT X]

variable (X) in
structure Ark (B : Shares) (η : ℝ) where
  total : B.total = 1
  pos : 0 < η
  le : η ≤ 1
  map : (B → X) → X → X
  gap_le (x z : B → X) (y t : X) :
    gap (map x y) (map z t) ≤
      η * B.avg (fun i => gap (x i) (z i)) + (1 - η) * gap y t
  rank (x y) : rk (map x y) = η * B.avg (fun i => rk (x i)) + (1 - η) * rk y
  shifts (x y a b) : map (fun i => shift (x i) a) (shift y b) =
    shift (map x y) (η * a + (1 - η) * b)
  const (y) : map (fun _ => y) y = y

end OAI.NumberTheory.Langlands.Rack
