module

public import Mathlib.Data.PNat.Basic

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck

/-!
# Three equal-pace single-colour supply lanes

The legacy, middle and literal lanes each use their own physical raw
schedule; categories compared in common decks.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Patchwork


open Supply

variable {I : Type} {U : UFrame I}

structure Mount (U : UFrame I) where
  a : Card U
  col : Col
  d : ℕ+

namespace Mount
variable (p : Mount U)

def b : Card U := {p.a with name := p.a.name + 1}

def c : Card U := {p.a with name := p.a.name + 2}

abbrev tempo := p.a.tempo
abbrev draft := p.tempo.design.seq
abbrev F : Face := {p.col}
abbrev dims : ℕ → ℕ := fun _ => p.d

structure Valid : Prop where
  shape : p.a.shape = p.F
  tempo : p.tempo.Valid

open scoped Classical

def ab : Deck U := {p.a,p.b}

def bc : Deck U := {p.b,p.c}

def all : Deck U := {p.a,p.b,p.c}

theorem a_ab : p.a ∈ p.ab := Finset.mem_insert_self ..
theorem b_ab : p.b ∈ p.ab := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
theorem b_bc : p.b ∈ p.bc := Finset.mem_insert_self ..
theorem c_bc : p.c ∈ p.bc := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)


theorem a_all : p.a ∈ p.all := Finset.mem_insert_self ..
theorem sub_bc : p.bc ⊆ p.all := Finset.subset_insert ..
theorem sub_ab : p.ab ⊆ p.all :=
  Finset.insert_subset p.a_all (Finset.singleton_subset_iff.mpr (p.sub_bc p.b_bc))

theorem synced {x} (h : x ∈ p.all) : x.tempo = p.tempo ∧ x.shape = p.a.shape := by
  simp only [all,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl <;> exact ⟨rfl,rfl⟩

theorem priority {x y} (h : x ∈ p.all) (k : y ∈ p.all) :
    x ≤ y :=
  ⟨le_of_eq ((p.synced h).1.trans (p.synced k).1.symm),
    ((p.synced h).2.trans (p.synced k).2.symm).subset⟩

namespace Valid
variable {p}

theorem all (v : p.Valid) : p.all.Valid where
  names x hx y hy e := by
    -- all else equal
    have s : x.tempo = y.tempo := (p.synced hx).1.trans (p.synced hy).1.symm
    have f : x.shape = y.shape := (p.synced hx).2.trans (p.synced hy).2.symm
    cases x; cases y
    exact congr (congr (congrArg Card.mk s) f) e
  tempo _ h := (p.synced h).1.symm ▸ v.tempo
  chain _ h _ k := .inl (p.priority h k)
  sep _ h _ k := by rw [(p.synced h).1,(p.synced k).1]; exact v.tempo.separated

theorem all_shape (v : p.Valid) {x} (h : x ∈ p.all) : x.shape = p.F :=
  (p.synced h).2.trans v.shape

end Valid

end Mount

end OAI.NumberTheory.Langlands.LatticeModifications.Patchwork
