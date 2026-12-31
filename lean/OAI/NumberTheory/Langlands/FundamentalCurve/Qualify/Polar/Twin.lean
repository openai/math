module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Polar.Alpha
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowMixed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowArrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.WindowEvalSize
import OAI.NumberTheory.Langlands.TensorStrip
import Mathlib.Analysis.Calculus.MeanValue
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowLattice

/-!
# Polarized slope identities
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Polar

open ArithmeticIntersections Arith Set Filter Topology
open scoped Ac
variable {R : Arith} {v : Place R} {A : R.Bundle} {d : ℝ}

local notation "L" => v.lft (-d) 0 A A
local notation "R'" => v.rgt (-d) 0 A A

def join (E : Win v d A) : Win v d (A.tensor A) := L E ⊔ R' E

def meet (E : Win v d A) : Win v d (A.tensor A) := L E ⊓ R' E

theorem mark_lft (s) :
    L (mark v d A s) = mark v d (A.tensor A) s := by
  unfold mark Place.slide
  rw [← v.lftMap_ker A A A (c := -s) (d := 0), v.lftMap_window]
  simp
  rfl

theorem mark_rgt (s) :
    R' (mark v d A s) = mark v d (A.tensor A) s := by
  unfold mark Place.slide
  rw [← v.rgtMap_ker A A A (c := -s) (d := 0), v.rgtMap_window]
  simp
  rfl

theorem Presented.join {E : Win v d A} {U : Sb A.obj} (h : Presented E U.proj) :
    Presented (join E) (U.proj ⊗ₐ U.proj) := by
  refine ⟨h.1.tensor h.1, ?_⟩
  rw [Sb.ker_proj_tensor, (v.reduce_rightExact (-d) 0).sub_sup, ← h.2, Sb.ker_proj,
    Polar.join, v.lft_image, v.rgt_image]

theorem square (ha : A.rank = 1) : (A.tensor A).rank = 1 :=
  (show (A.tensor A).rank = A.rank * A.rank from R.rank_tensor ..).trans (by rw [ha, one_mul])

variable [SlopeTensor R] (e : v.Eval) (ha : A.rank = 1)
include ha

theorem alpha_join (E : Win v d A) {s} (hs : s ∈ Icc 0 d) :
    alpha e (join E) s = 1 - (1 - alpha e E s) ^ 2 := by
  rcases lt_or_eq_of_le hs.2 with lt | rfl
  · obtain ⟨U, h⟩ := exists_presented E
    rw [h.join.alpha_eq e ⟨hs.1, lt⟩, h.alpha_eq e ⟨hs.1, lt⟩, e.slope_tensor,
      square ha, ha]
    ring
  · simp [alpha, ha, square ha]

theorem length_meet (E : Win v d A) {s} (hs : s ∈ Icc 0 d) :
    length e (meet E) s = 2 * length e E s - length e (join E) s := by
  let F := E ⊓ mark v d A s
  have j : length e (join F) s = length e (join E) s :=
    length_eq_of_alpha e hs (fun t ht => by
      have h : t ∈ Ico 0 d := ⟨hs.1.trans ht.1, ht.2⟩
      rw [alpha_join e ha F ⟨h.1, h.2.le⟩, alpha_join e ha E ⟨h.1, h.2.le⟩,
        alpha_cap e E h ht.1])
  have cap : join F ≤ mark v d (A.tensor A) s :=
    sup_le ((v.lft_mono ..) (show F ≤ _ from inf_le_right) |>.trans_eq (mark_lft s))
      ((v.rgt_mono ..) (show F ≤ _ from inf_le_right) |>.trans_eq (mark_rgt s))
  have cap' : meet E ⊓ mark v d (A.tensor A) s = meet F := by
    unfold meet
    rw [v.lft_inf, v.rgt_inf, mark_lft, mark_rgt]
    exact (inf_inf_inf_comm .. |>.trans (by rw [inf_idem])).symm
  rw [← j, length, length, length, inf_eq_left.mpr cap, cap']
  have eq := (e.subrank (v.isLocal_reduce ..)).mod (L F) (R' F)
  simp only [Place.Eval.subrank_apply, e.len_lft, e.len_rgt, ha] at eq
  change _ = 2 * e.len F.obj - _
  unfold join meet
  linarith only [eq]

theorem alpha_meet (E : Win v d A) {s} (hs : s ∈ Icc 0 d) :
    alpha e (meet E) s = (alpha e E s) ^ 2 := by
  rcases lt_or_eq_of_le hs.2 with lt | rfl
  · have h : s ∈ Ico 0 d := ⟨hs.1, lt⟩
    have eq := alpha_via e (meet E) h
      (((hasDeriv_length e E h).const_mul 2).sub (hasDeriv_length e (join E) h))
      (fun _ ht => length_meet e ha E ⟨hs.1.trans ht.1, ht.2⟩)
    rw [alpha_join e ha E hs] at eq
    linarith only [eq]
  · simp [alpha, ha, square ha]

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Polar
