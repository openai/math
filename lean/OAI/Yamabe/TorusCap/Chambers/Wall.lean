module

public import OAI.Yamabe.TorusCap.Chambers.Basic

/-!
# Rank-one wall test descriptors

Purely numerical data needed at a wall; purely numerical consequence desired there.
"Wall" does not mean codimension-one face of a chamber here: we use points where a
whole string of matter weights is resonant.
-/

namespace OAI

@[expose] public section
noncomputable section

namespace Yamabe.TorusCap.Chambers
open Yamabe.Monopole

/-- Descriptor of a wall comparison.

Center `t`, with just one axis having resonant adjoint roots. Matter resonances
exactly a doublet or triplet string and its negative. We give the string in
descending order for the positive root selected by `upper`. The coefficients
off the resonant axis are common and not all zero (`constant`, `moving`).

Supply an incident chamber (`sector`) for each cut index `k`, 0 through the
length of the string. Its `plus` selection at `t` must consist of the first `k`
weights of the string and the negatives of the rest. (Here `sector` denotes
an angular sector, not a sector for the exterior bundle.) -/
structure Wall where
  t : TorusAngles
  t_mem : t ∈ grid
  axis : Fin 3
  n : ℕ
  n_valid : n = 2 ∨ n = 3
  weight : Fin n → Weight
  axial (i : Fin n) :
    (weight i).coeff axis.castSucc =
      (if upper t axis then (1 : ℤ) else -1) * ((n : ℤ) - 1 - 2 * i.val)
  constant (k : Fin 4) (hk : k ≠ axis.castSucc) (i j : Fin n) :
    (weight i).coeff k = (weight j).coeff k
  moving : ∃ k : Fin 4, k ≠ axis.castSucc ∧ ∀ i, (weight i).coeff k ≠ 0
  roots (k : Fin 3) : (∃ m : ℤ, 2 * t k.castSucc = m) ↔ k = axis
  resonant (w : Weight) : (∃ m : ℤ, w.eval t = m) ↔ ∃ i, w = weight i ∨ w = (weight i).flip
  sector : Fin (n + 1) → Chamber
  incident (k : Fin (n + 1)) : t ∈ (sector k).cell
  plus (k : Fin (n + 1)) (w : Weight) :
    w ∈ (sector k).plus t ↔ ∃ i, w = if i.val < k.val then weight i else (weight i).flip

/-- IsThirdAxisDoublet case where we will use a signed relation. -/
def Wall.IsThirdAxisDoublet (w : Wall) : Prop :=
  w.axis = 2 ∧ w.n = 2

/-- Vanishing propagation at any wall. Also a signed identity in the special case:
there are three slot values, and they form an arithmetic progression. -/
def WallLaw (w : Wall) (d : Fin (w.n + 1) → ℤ) : Prop :=
  (∀ i, (∀ j, j ≠ i → d j = 0) → d i = 0) ∧
  (w.IsThirdAxisDoublet → d 0 + d 2 = 2 * d 1)

end Yamabe.TorusCap.Chambers

end

end

end OAI
