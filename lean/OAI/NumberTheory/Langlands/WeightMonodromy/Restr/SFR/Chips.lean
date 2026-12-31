module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Site
import OAI.NumberTheory.Langlands.Band.Pieces

/-!
Mask chopping law.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

variable {Y : Type}

def Thin (J : Band Y) : Prop := J.span ≤ 1/10

theorem Thin.down {J K : Band Y} (h : Thin K) (le : J ≤ K) : Thin J :=
  (Band.span_mono le).trans h

namespace Chips

variable (J : Band Y)

def count : ℕ := ⌈J.span / (1/10)⌉₊

def slice (i : ℕ) : Band Y :=
  J ⊓ Band.Ico (J.left + i*(1/10)) (J.left + (i+1:ℝ)*(1/10))

def Index := {i : Fin (count J) // slice J i.val ≠ ⊥}

noncomputable instance : Fintype (Index J) := by
  classical
  unfold Index
  infer_instance

def part (i : Index J) := slice J i.val.val

theorem ne (i) : part J i ≠ ⊥ := i.property

theorem le (i) : part J i ≤ J := inf_le_left

theorem thin (i) : Thin (part J i) := by
  have le : part J i ≤ Band.Ico _ _ := inf_le_right
  have a := Band.le_left (ne J i) le
  have b := Band.right_le (ne J i) le
  unfold Thin Band.span
  linarith only [a,b]

private theorem test {s y} (h : (s,y) ∈ J) (i) :
    (s,y) ∈ slice J i ↔ ⌊(s-J.left)/(1/10)⌋₊ = i := by
  have lo := (J.le_hull h).1
  rw [slice, Band.mem_inf, and_iff_right h, Band.mem_Ico, Set.mem_Ico,
    Nat.floor_eq_iff (div_nonneg (sub_nonneg.mpr lo) (by norm_num))]
  dsimp
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem disj : Pairwise fun i j => Disjoint (part J i) (part J j) := by
  intro i j ne
  refine Band.disjoint_iff.mpr fun s y hi hj => ne ?_
  have t := test J (le J i hi)
  exact Subtype.ext (Fin.ext (((t _).mp hi).symm.trans ((t _).mp hj)))

theorem cover : Finset.univ.sup (part J) = J := by
  refine (Finset.sup_le fun i _ => le J i).antisymm (Band.le_iff.mpr ?_)
  intro s y h
  let i := ⌊(s-J.left)/(1/10)⌋₊
  have range : i < count J := by
    obtain ⟨lo,hi⟩ := J.le_hull h
    apply Nat.lt_ceil.mpr
    apply (Nat.floor_le (div_nonneg (sub_nonneg.mpr lo) (by norm_num))).trans_lt
    exact div_lt_div_of_pos_right (sub_lt_sub_right hi _) (by norm_num)
  have mem := (test J h i).mpr rfl
  have ne : slice J i ≠ ⊥ := fun eq => Band.notMem_bot (eq ▸ mem)
  exact Band.mem_finset_sup.mpr ⟨⟨⟨i,range⟩,ne⟩, Finset.mem_univ _, mem⟩

variable {J} {S M : ℝ}

theorem narrow (h : Narrow J S M) (i) : Narrow (part J i) S M where
  radius := h.radius
  one := h.one
  pieces := h.pieces.inf_Ico _ _
  support := (le J i).trans h.support

theorem few (h : Narrow J S M) : Fintype.card (Index J) ≤ 3 := by
  have card := Fintype.card_le_of_injective (fun i : Index J => i.val) Subtype.val_injective
  rw [Fintype.card_fin] at card
  apply card.trans (Nat.ceil_le.mpr ?_)
  have hi := h.short.trans (Real.log_le_sub_one_of_pos (by norm_num))
  norm_num
  linarith

end Chips
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
