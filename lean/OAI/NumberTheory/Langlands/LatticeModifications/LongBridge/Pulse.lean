module

public import OAI.NumberTheory.Langlands.AbelSb

import OAI.NumberTheory.Langlands.ConcreteBasic

/-! Powers of a central operator. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

namespace Pulse

variable {C D : Ac} {X Y Z : C}

/-- A power of an endomorphism. -/
def iter (f : Mor X X) : ℕ → Mor X X
| 0 => aid X
| n+1 => f ≫ₐ iter f n

@[simp] lemma iter_zero (f : Mor X X) : iter f 0 = aid X := rfl

lemma iter_succ (f : Mor X X) (n : ℕ) : iter f (n+1) = f ≫ₐ iter f n := rfl

lemma iter_add (f : Mor X X) (m n : ℕ) : iter f (m+n) = iter f m ≫ₐ iter f n := by
  induction m with
  | zero => simp
  | succ m h => rw [Nat.succ_add, iter_succ, h, iter_succ, Mor.seq_assoc]

lemma map_iter (F : AF C D) (f : Mor X X) (n : ℕ) :
    F.map (iter f n) = iter (F.map f) n := by
  induction n with
  | zero => exact F.map_aid X
  | succ n h => rw [iter_succ, iter_succ _ n, F.map_seq, h]

variable (a : AT (AF.id C) (AF.id C))

def beat (n : ℕ) (X : C) : Mor X X :=
  iter (a.app X) n

@[simp] lemma zero (X : C) : beat a 0 X = aid X := rfl

@[simp] lemma one (X : C) : beat a 1 X = a.app X :=
  Mor.seq_aid _

lemma add (m n : ℕ) (X : C) : beat a (m+n) X = beat a m X ≫ₐ beat a n X :=
  iter_add _ m n

lemma succ (n : ℕ) (X : C) : beat a (n+1) X = a.app X ≫ₐ beat a n X := rfl

lemma natural (n : ℕ) (f : Mor X Y) :
    beat a n X ≫ₐ f = f ≫ₐ beat a n Y := by
  induction n with
  | zero => simp
  | succ n h =>
    have e : a.app X ≫ₐ f = f ≫ₐ a.app Y := (a.natural f).symm
    rw [succ, Mor.seq_assoc, h, ← Mor.seq_assoc, e, Mor.seq_assoc, ← succ]

/-- Killed by a specified power of the period. -/
def Out (n : ℕ) (X : C) : Prop := beat a n X = 0

variable {a} {m n : ℕ}

lemma Out.mono (hx : Out a n X) (h : n ≤ m) : Out a m X := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold Out at *
  rw [add, hx, Mor.zero_seq]

variable [Abel C]

lemma Out.sub (hx : Out a n X) {f : Mor Y X} (m : f.Monic) : Out a n Y := by
  unfold Out at *
  rw [← m.cancel, natural, hx, Mor.seq_zero, Mor.zero_seq]

lemma Out.quot (hx : Out a n X) {f : Mor X Y} (m : f.Epic) : Out a n Y := by
  unfold Out at *
  rw [← m.cancel, ← natural, hx, Mor.zero_seq, Mor.seq_zero]

omit [Abel C] in
lemma Out.bip (hx : Out a n X) (hy : Out a n Y) : Out a n (bip X Y) := by
  unfold Out at *
  apply bip.ext_out
  · rw [← natural, hx, Mor.zero_seq, Mor.seq_zero]
  · rw [← natural, hy, Mor.zero_seq, Mor.seq_zero]

lemma out_quot (a : AT (AF.id C) (AF.id C)) (n : ℕ) (X : C) :
    Out a n (beat a n X).range.quot := by
  unfold Out
  rw [← (beat a n X).range.proj_epic.cancel, ← natural, Mor.seq_range_proj, Mor.seq_zero]

lemma Out.next (h : Out a (n+1) X) : Out a n (a.app X).range.obj := by
  unfold Out at *
  rw [← (a.app X).range.incl_monic.cancel, natural, Mor.zero_seq]
  rw [succ] at h
  refine Mor.ext fun x => ?_
  have : (a.app X).range.incl x ∈ (a.app X).range := by exact Sb.incl_mem _ x
  obtain ⟨y,e⟩ := Mor.mem_range.mp this
  rw [Mor.seq_apply, ← e, ← Mor.seq_apply]
  erw [h, Mor.zero_apply, Mor.zero_apply]

end Pulse

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
