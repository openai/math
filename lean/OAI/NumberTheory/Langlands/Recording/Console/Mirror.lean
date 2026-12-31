module

public import OAI.NumberTheory.Langlands.Recording.Console.Strip

/-! Two reflections related by shift. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Recording.Console

open scoped Ac

namespace Mirror

section

variable {C : Ac.{0}} {J : Type} [Fintype J] {X : C}
    (p : BiproData (fun _ : J => X)) (σ : J → J)

def perm := ∑ i, p.proj i ≫ₐ p.incl (σ i)

theorem feed (c : J) : p.incl c ≫ₐ perm p σ = p.incl (σ c) := by
  rw [perm,Mor.seq_sum,Finset.sum_eq_single c]
  · rw [← Mor.seq_assoc,p.diag,Mor.aid_seq]
  · intro i _ h
    rw [← Mor.seq_assoc,p.off (Ne.symm h),Mor.zero_seq]
  · simp

theorem read (s : Function.Involutive σ) (r : J) :
    perm p σ ≫ₐ p.proj r = p.proj (σ r) := by
  refine p.ext_out fun c => ?_
  rw [← Mor.seq_assoc,feed]
  by_cases h : c = σ r
  · rw [h,s,p.diag,p.diag]
  · have h' : σ c ≠ r := fun g => h (by rw [← g,s])
    rw [p.off h,p.off h']

theorem twice (s : Function.Involutive σ) : perm p σ ≫ₐ perm p σ = aid _ :=
  p.ext_out fun c => by rw [← Mor.seq_assoc,feed,feed,s,Mor.seq_aid]

end

variable {n : ℕ}

def row (i : Fin (n+1)) : Fin (n+1) :=
  if i.val = n then i else ⟨n-1-i.val, by omega⟩

def col (i : Fin (n+1)) : Fin (n+1) := ⟨n-i.val, by omega⟩

theorem col_twice : Function.Involutive (@col n) := by
  intro i; ext; simp only [col]; omega

theorem row_twice : Function.Involutive (@row n) := by
  intro i
  by_cases h : i.val = n
  · simp [row,h]
  · ext; simp [row,h,show n-1-i.val ≠ n by omega]; omega

variable {C : Ac.{0}} {X : C}
    (p : BiproData (fun _ : Fin (n+1) => X))
    (x y : Mor X X)

def train : Mor p.obj p.obj :=
  p.matrix p fun r c => if c = r then x else if c.val = r.val+1 then y else 0

variable {c r : Fin (n+1)}

theorem track_zero (l : c ≤ r) :
    p.entry p (train p x y) r c = if c = r then x else 0 := by
  rw [train,p.entry_matrix]
  have h : c.val ≠ r.val+1 := by omega
  simp [h]

theorem track_one (l : c ≤ r) (h : r.val ≠ n) :
    p.entry p (perm p col ≫ₐ train p x y ≫ₐ perm p row) r c =
      if c = r then y else 0 := by
  calc
    _ = p.entry p (train p x y) (row r) (col c) := by
      unfold BiproData.entry
      simp only [Mor.seq_assoc,read p row row_twice]
      rw [← Mor.seq_assoc,feed]
    _ = _ := by
      rw [train,p.entry_matrix]
      have ne : col c ≠ row r := by
        intro e
        have v := congrArg Fin.val e
        simp [row,h,col] at v
        omega
      rw [ite_eq_right ne]
      have iff : (col c).val = (row r).val+1 ↔ c = r := by
        simp [row,h,col]
        omega
      simp only [iff]

end Mirror

end OAI.NumberTheory.Langlands.Recording.Console
