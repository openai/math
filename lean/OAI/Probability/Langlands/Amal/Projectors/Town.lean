module

public import OAI.Probability.Langlands.Amal.Projectors.Crowd
public import OAI.Probability.Langlands.Amal.Projectors.Billboard
public import OAI.Probability.Langlands.GridSpectrum

/-!
# Big battery realizing countably many blocks and two extra rows
-/

@[expose] public section
noncomputable section

namespace OAI.Probability.Langlands.Amal.Projectors

open NumberTheory.Langlands

open GridSpectrum Bridge Port
open scoped Ac

variable {A B : Ac.{0}}
  [Tensor A] [Abel A] [Measured A]
  [Tensor B] [Abel B] [Measured B]
  {j : TFun A B} {prob : List (ℕ × ℕ) → ℝ}
  (b : Bridge j prob)

abbrev Block := Crowd (fun i : Bool × ℕ => obj b.row b.col i.1)

structure Town where
  island : Block b
  all : Crowd (Sum.elim (fun _ : ℕ => island.dst) (fun _ : Bool => b.row))

theorem town [TensorMeasured A] (ha : BatterySequences A) : Nonempty (Town b) := by
  obtain ⟨r⟩ : Nonempty (Block b) := crowd ha _ (fun
    | (false,_) => b.row_len
    | (true,_) => b.col_len)
  exact (crowd ha _ (fun
      | .inl _ => r.len_one
      | .inr _ => b.row_len)).map (Town.mk r)

namespace Town

variable {b} (T : Town b)

abbrev W := T.island.dst
abbrev V := T.all.dst
abbrev house (i : ℕ) : Port T.W T.V := T.all.seat (.inl i)
abbrev extra (c : Bool) : Port b.row T.V := T.all.seat (.inr c)
abbrev gate (c : Bool) (n : ℕ) : Port (obj b.row b.col c) T.W :=
  T.island.seat (c,n)

abbrev entry (c : Bool) (k : ℕ × ℕ) :=
  (T.gate c k.2).trans (T.house k.1)

theorem entry_extra (c k d) : (T.entry c k).Apart (T.extra d) :=
  (T.all.apart (show Sum.inl k.1 ≠ Sum.inr d by simp)).through
    ⟨_,rfl⟩ (.refl _)

theorem entry_entry {c d : Bool} {k l : ℕ × ℕ} (h : (c,k) ≠ (d,l)) :
    (T.entry c k).Apart (T.entry d l) := by
  obtain ⟨i,n⟩ := k
  obtain ⟨j,m⟩ := l
  by_cases he : i = j
  · subst j
    exact (T.island.apart (show (c,n) ≠ (d,m) from fun ha => h (by cases ha; rfl))).post _
  · have ha : (Sum.inl i : ℕ ⊕ Bool) ≠ .inl j := by simpa
    exact (T.all.apart ha).through ⟨_,rfl⟩ ⟨_,rfl⟩

def rows : ((ℕ × ℕ) ⊕ Bool) ≃ ℕ := Classical.choice inferInstance
def cols : (ℕ × ℕ) ≃ ℕ := Classical.choice inferInstance

def test : Test := ⟨rows.toEmbedding, cols.toEmbedding⟩


def addr : (c : Bool) → ℕ → Port (obj b.row b.col c) T.V
  | false, n => Sum.elim (T.entry false) T.extra (rows.symm n)
  | true, n => T.entry true (cols.symm n)

theorem addr_rows (k) : T.addr false (test.row k) =
    Sum.elim (T.entry false) T.extra k := by simp [addr,test]

theorem addr_cols (k) : T.addr true (test.col k) = T.entry true k := by simp [addr,test]

theorem cross_apart (m n) : (T.addr false m).Apart (T.addr true n) := by
  rw [addr, addr]
  cases rows.symm m with
  | inl _ => exact T.entry_entry (by simp)
  | inr _ => exact (T.entry_extra ..).symm

def billboard : Billboard b T.V where
  len_one := T.all.len_one
  seat := T.addr
  apart := by
    rintro (_|_) m (_|_) n h
    · have h' : rows.symm m ≠ rows.symm n := by simpa using h
      rw [addr,addr]
      generalize rows.symm m = i at h' ⊢
      generalize rows.symm n = j at h' ⊢
      cases i <;> cases j
      · exact T.entry_entry (by simpa using h')
      · exact T.entry_extra ..
      · exact (T.entry_extra ..).symm
      · exact T.all.apart (by simpa using h')
    · exact T.cross_apart ..
    · exact (T.cross_apart ..).symm
    · exact T.entry_entry (by simpa using h)

end Town
end OAI.Probability.Langlands.Amal.Projectors
