module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Frame
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Liquid
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Frame.Pockets
import OAI.NumberTheory.Langlands.SbFactor
import Mathlib.Data.Fintype.BigOperators

/-! # Receipts from the frame -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open Recording
open scoped Ac

variable {E : Ac.{0}} [Abel E] {T : E} {J : Type}

namespace Label

@[elab_as_elim]
def cases {motive : Label J → Sort*} (bot : motive ⊥) (mid : ∀ j, motive (Frame.label j))
    (top : motive ⊤) (x : Label J) : motive x :=
  Option.rec (motive := motive) top (fun y => Option.rec (motive := fun z => motive (some z))
    bot mid y) x

def list {A : Type*} (x : A) (m : J → A) (y : A) : Label J → A :=
  cases x m y

lemma sum [Fintype J] (g : Label J → ℝ) :
    ∑ l, g l = g ⊤ + (g ⊥ + ∑ j, g (Frame.label j)) := by
  change ∑ l : Option (Option J), _ = _
  erw [Fintype.sum_option,Fintype.sum_option]
  rfl

end Label

namespace Frame.Valid

variable [Fintype J] [LinearOrder J] {F : Frame T J} (v : F.Valid)

include v
lemma receipt {H : E} {middle : J → E} {f : Mor H F.Z} (m : f.Monic)
    (k : f.range = F.h.ker)
    (e : ∀ j, ∃ p : Mor F.X (middle j), ∀ x, p x = 0 ↔ F.e j x = 0)
    (l : Label J) :
    Receipt (F.flag (Set.Iio l)) (F.flag (Set.Iic l))
      (Label.list H middle F.z.range.quot l) := by
  cases l using Label.cases with
  | top =>
    rw [v.flag_post]
    change Receipt _ _ F.z.range.quot
    exact fun _ g _ => ⟨g ≫ₐ F.z.range.proj, by ext; simp⟩
  | bot =>
    rw [v.flag_first, ←k]
    have empty : F.flag (Set.Iio ⊥) = ⊥ := by simp [Frame.flag]
    change Receipt _ _ H
    rw [empty]
    intro Y g r
    obtain ⟨a,rfl⟩ := (m.seq v.monic).exists_lift g (by
      rintro _ h
      obtain ⟨z,⟨x,rfl⟩,rfl⟩ := r h
      exact ⟨x, by simp⟩)
    use a
    ext
    simp only [Mor.mem_ker,Mor.mem_pull,Mor.seq_apply,Sb.mem_bot]
    rw [v.monic.eq_zero,m.eq_zero]
  | mid j =>
    change Receipt _ _ (middle j)
    rw [F.flag_lt, F.flag_le]
    intro Y g r
    obtain ⟨p,h⟩ := e j
    obtain ⟨a,rfl⟩ := v.monic.exists_lift g (r.trans (v.pocket_le _))
    use a ≫ₐ F.h ≫ₐ p
    ext x
    have jle := (v.pocket_mem (a x) (Set.Iic j)).mp (r (Mor.mem_range.mpr ⟨x,by simp⟩))
    simp only [Mor.mem_ker,Mor.mem_pull,Mor.seq_apply,v.pocket_mem,h]
    constructor
    · intro u i b
      rcases lt_or_ge j i with w|w
      · exact jle i (not_le.mpr w)
      · rwa [le_antisymm w (le_of_not_gt b)]
    · intro w; exact w j (lt_irrefl _)

end Frame.Valid

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
