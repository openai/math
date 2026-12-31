module

public import OAI.NumberTheory.Langlands.RankedGrade
public import OAI.NumberTheory.Langlands.RankedInterval
public import OAI.Combinatorics.Langlands.Pi
public import OAI.NumberTheory.Langlands.RankMono.RankMono
import Mathlib.Algebra.BigOperators.Fin

/-!
# Finite staircases and grading

Grade a ranked lattice by an increasing chain, into the product of the successive intervals.
This is the basic example of a rank-preserving monotone map. E.g. Paper 8
`def:packet-reduction` and `con:packet-tangent`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

/-- An increasing chain, bottom to top; `n` is the number of layers. -/
structure RankStair (n : ℕ) (L : Type*) [Preorder L] [Bot L] [Top L] where
  toFun : Fin (n + 1) → L
  monotone : Monotone toFun
  first : toFun 0 = ⊥
  last : toFun (Fin.last n) = ⊤

namespace RankStair

open Combinatorics.Langlands

variable {L : Type*} {n : ℕ}

section

variable [Preorder L] [Bot L] [Top L] (c : RankStair n L)

instance : CoeFun (RankStair n L) (fun _ => Fin (n + 1) → L) := ⟨toFun⟩

attribute [simp] first last

@[ext] theorem ext {c d : RankStair n L} (h : ∀ i, c i = d i) : c = d := by
  have e : c.toFun = d.toFun := funext h
  cases c; cases d; cases e; rfl

theorem step (i : Fin n) : c i.castSucc ≤ c i.succ := c.monotone (Nat.le_succ i.val)

/-- Product of the `n` layers. -/
abbrev Gr := ∀ i, RankIcc (c.step i)

end

theorem sum_step {G : Type*} [AddCommGroup G] (f : Fin (n + 1) → G) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_sub_iff_add_eq_add,
    add_comm, ← Fin.sum_univ_succ f, Fin.sum_univ_castSucc, add_comm]

variable [CompleteLattice L] [Ranked L] [CutOK L]
variable (c : RankStair n L)

/-- Grading by a finite chain. -/
def grade : RankMono L c.Gr where
  toFun x i := RankIcc.cut _ x
  monotone _ _ h i := RankIcc.cut_mono _ h
  map_bot := funext fun i => RankIcc.ext (show grCut _ _ _ = _ by simp [grCut])
  map_top := funext fun i => RankIcc.ext
    (show grCut _ _ _ = _ by simp [grCut, sup_eq_left.mpr (c.step i)])
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply x := by
    rw [one_mul, rk_pi]
    have hr i : rk (RankIcc.cut (c.step i) x) =
        rk (x ⊓ c i.succ) - rk (x ⊓ c i.castSucc) :=
      rk_grCut_sub (c.step i) x
    simpa only [hr, first, last, inf_top_eq, inf_bot_eq, CutOK.rk_bot, sub_zero]
      using sum_step (fun j => rk (x ⊓ c j))

@[simp] theorem grade_scale : c.grade.scale = 1 := rfl

theorem grade_val (x : L) (i : Fin n) :
    (c.grade x i).val = grCut (c i.castSucc) (c i.succ) x := rfl

/-- If one cut fits into the chain, grading preserves intersections with it. -/
theorem grade_inf {x : L} (hx : ∀ i, x ≤ c i ∨ c i ≤ x) (y : L) :
    c.grade (x ⊓ y) = c.grade x ⊓ c.grade y := by
  refine funext fun i => RankIcc.ext ?_
  rw [Pi.inf_apply, RankIcc.val_inf]
  simp only [grade_val, grCut]
  rcases hx i.castSucc with H|H
  · rw [sup_eq_right.mpr (inf_le_left.trans (inf_le_left.trans H)),
      sup_eq_right.mpr (inf_le_left.trans H), inf_eq_left.mpr le_sup_right]
  · have h := le_inf H (c.step i)
    rw [sup_eq_left.mpr h, ← inf_sup_assoc_of_le _ h]
    rw [← inf_inf_inf_comm x y, inf_idem]

end RankStair

end OAI.NumberTheory.Langlands
