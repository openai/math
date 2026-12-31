module

public import OAI.NumberTheory.Langlands.Score.PiScore
public import OAI.NumberTheory.Langlands.IndepPair.ScoreTensor
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Products on the left of a tensor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.IndepPair

open Combinatorics.Langlands

variable {ι : Type*} {L : ι → Type*} {M : Type*} {N : ι → Type*} [Finite ι]

section Pair

variable [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)] [∀ i, Ranked (L i)]
  [Lattice M] [BoundedOrder M] [Ranked M]
  [∀ i, Lattice (N i)] [∀ i, BoundedOrder (N i)] [∀ i, Ranked (N i)]
  (P : ∀ i, IndepPair (L i) M (N i))

/-- Tensor structure on a product, distributing over left coordinates. -/
def piLeft : IndepPair (∀ i, L i) M (∀ i, N i) where
  left := {
    toFun x i := (P i).left (x i)
    map_sup' x y := funext fun i => map_sup _ (x i) (y i)
    map_inf' x y := funext fun i => map_inf _ (x i) (y i)
    map_top' := funext fun i => map_top (P i).left
    map_bot' := funext fun i => map_bot (P i).left }
  right := {
    toFun x i := (P i).right x
    map_sup' x y := funext fun i => map_sup (P i).right x y
    map_inf' x y := funext fun i => map_inf (P i).right x y
    map_top' := funext fun i => map_top (P i).right
    map_bot' := funext fun i => map_bot (P i).right }
  rk_inf x y := by
    let := Fintype.ofFinite ι
    rw [rk_pi, rk_pi, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => (P i).rk_inf (x i) y)

@[simp] theorem left_piLeft (x : ∀ i, L i) (i : ι) :
    (piLeft P).left x i = (P i).left (x i) := rfl

@[simp] theorem right_piLeft (y : M) (i : ι) :
    (piLeft P).right y i = (P i).right y := rfl

@[simp] theorem rect_piLeft (x : ∀ i, L i) (y : M) (i : ι) :
    (piLeft P).rect x y i = (P i).rect (x i) y := rfl

end Pair

variable [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
  [CompleteLattice M] [Ranked M] [CutOK M]
  [∀ i, CompleteLattice (N i)] [∀ i, Ranked (N i)] [∀ i, CutOK (N i)]
  (P : ∀ i, IndepPair (L i) M (N i))

@[simp] theorem coord_tensor_piLeft (F : Score (∀ i, L i)) (G : Score M) (i : ι) :
    ((piLeft P).tensor F G).coord i = (P i).tensor (F.coord i) G := by
  rw [tensor, tensor, Score.coord_add]
  rfl

end OAI.NumberTheory.Langlands.IndepPair
