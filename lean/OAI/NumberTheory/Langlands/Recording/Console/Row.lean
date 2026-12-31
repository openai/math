module

public import OAI.NumberTheory.Langlands.Recording.Console.Treble
public import OAI.NumberTheory.Langlands.Recording.Console.Hiss

/-! One dirty row. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Recording.Console

open scoped Ac

namespace Strip

variable {I : Type} {C : Ac.{0}} [Tensor C]
    {A : Room I C} {J : Type} [Finite J] [DecidableEq J] (s : Strip A J)

theorem cut (f : s.rack.End) (k r c : J) :
    s.cell (f ≫ₛ s.unit k k) r c = if r = k then s.cell f r c else 0 := by
  simp only [cell,unit,assoc]
  split
  · subst k
    rw [matched,chain_id]
  · rename_i h
    rw [s.off (Ne.symm h)]
    simp

theorem repeat_cell (g : A.End) (r c : J) :
    s.cell (s.repeatOn g) r c = if c = r then g else 0 := by
  rw [cell, ← assoc,s.inc_repeat,assoc]
  split
  · subst c
    rw [matched,chain_id]
  · rename_i h
    rw [s.off h,chain_zero]

omit [DecidableEq J] in
theorem cut_small [Abel C] [Measured C] (f : s.rack.End) (k : J) :
    s.rack.Small (f ≫ₛ s.unit k k) (1 / Nat.card J) := by
  let : Nonempty J := ⟨k⟩
  have pos : 0 < (Nat.card J : ℝ) := by exact_mod_cast Nat.card_pos
  intro i j
  rw [unit, ← assoc]
  change _ ≤ _ * len C (s.pairing i j).obj
  rw [copylen,one_div,inv_mul_cancel_left₀ pos.ne']
  exact ((len C).rk_seq_le_right _ (s.inc k i j)).trans ((len C).rk_le_src _)

end Strip

namespace Play

variable {I : Type} {C : Ac.{0}} [Tensor C]
variable [Abel C] [Measured C] [TensorMeasured C]
    {m : Motion I C} {L δ : ℝ}
    {A : Room I C} (z : Play m L δ A)
include z

theorem one_row {J : Type} [Finite J] [Nonempty J] [LinearOrder J]
    (s : Strip A J) (k : J) (f : s.rack.End) (g : A.End)
    (h : ∀ c r, c ≤ r → r ≠ k → s.cell f r c = if c = r then g else 0) :
    m.shear _ g ≤ m.shear _ f + L * √(1 / Nat.card J) := by
  let d := s.repeatOn g - f
  let f' := f + d ≫ₛ s.unit k k
  have u (c r) (le : c ≤ r) : s.cell f' r c = if c = r then g else 0 := by
    have a : s.cell f' r c = s.cell f r c + s.cell (d ≫ₛ s.unit k k) r c := by
      simp [Strip.cell,f',chain_add,add_chain]
    have b : s.cell d r c = s.cell (s.repeatOn g) r c - s.cell f r c := by
      simp [d,Strip.cell,chain_sub,sub_chain]
    rw [a,s.cut,b,s.repeat_cell]
    split
    · rw [add_sub_cancel]
    · rename_i ne
      rw [add_zero,h _ _ le ne]
  refine (z.upper s (f := f') (fun c => by rw [u _ _ le_rfl, ite_eq_left rfl])
    (fun c r l => by rw [u _ _ l.le,ite_eq_right l.ne])).trans ?_
  exact ((z.rack s).add ..).trans (add_le_add_right
    ((z.rack s).support (by positivity) (s.cut_small d k)) _)

end Play

end OAI.NumberTheory.Langlands.Recording.Console
