module

public import OAI.Probability.Langlands.Amal.Slots
import Mathlib.Basic.Denumerable

/-!
# Grid palette bookkeeping
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Amal


namespace Grid

/-- Zero contributes row color; remaining colors are a whole palette. -/
def cons (r : ℕ) (c : ℕ ↪ ℕ) (h : r ∉ Set.range c) : ℕ ↪ ℕ where
  toFun := fun
    | 0 => r
    | n+1 => c n
  inj' := by
    rintro (_|i) (_|j) e
    · rfl
    · exact (h ⟨j,e.symm⟩).elim
    · exact (h ⟨i,e⟩).elim
    · exact congrArg _ (c.injective e)

@[simp] theorem cons_zero (r c h) : cons r c h 0 = r := rfl
@[simp] theorem cons_succ (r c h n) : cons r c h (n+1) = c n := rfl

def tail : ℕ ↪ ℕ := ⟨Nat.succ,Nat.succ_injective⟩

@[simp] theorem tail_apply (k) : tail k = k+1 := rfl

theorem zero_not_tail : 0 ∉ Set.range tail := by simp [Set.mem_range]

theorem union_range_tail : {0} ∪ Set.range tail = Set.univ :=
  Set.eq_univ_of_forall fun
    | 0 => .inl rfl
    | n+1 => .inr ⟨n,rfl⟩

theorem range_cons (r c h) : Set.range (cons r c h) = {r} ∪ Set.range c :=
  Set.ext fun _ => by
    constructor
    · rintro ⟨(_|n),rfl⟩
      · exact .inl rfl
      · exact .inr ⟨n,rfl⟩
    · rintro (h|⟨n,rfl⟩)
      · exact ⟨0,h.symm⟩
      · exact ⟨n+1,rfl⟩

@[no_expose] def loom : ℕ ⊕ ℕ × ℕ ≃ ℕ := Denumerable.eqv _

def row : ℕ ↪ ℕ where
  toFun i := loom (.inl i)
  inj' _ _ h := Sum.inl.inj (loom.injective h)

def col (j : ℕ) : ℕ ↪ ℕ where
  toFun k := loom (.inr (j,k))
  inj' _ _ h := (Prod.mk.inj (Sum.inr.inj (loom.injective h))).2

theorem col_apart {i j : ℕ} (h : i ≠ j) : Disjoint (Set.range (col i)) (Set.range (col j)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨k,rfl⟩ ⟨n,e⟩
  exact h (Prod.mk.inj (Sum.inr.inj (loom.injective e.symm))).1

theorem apart (i j : ℕ) : row i ∉ Set.range (col j) := by
  rintro ⟨k,h⟩; cases loom.injective h

def cell (i j : ℕ) : ℕ ↪ ℕ := cons (row i) (col j) (apart i j)

@[simp] theorem cell_zero (i j) : cell i j 0 = row i := rfl
@[simp] theorem cell_succ (i j k) : cell i j (k+1) = col j k := rfl

theorem range_cell (i j) : Set.range (cell i j) = {row i} ∪ Set.range (col j) :=
  range_cons ..

variable (f g : ℕ ↪ ℕ)

def rewire : ℕ ↪ ℕ where
  toFun := loom ∘ Sum.map f (Prod.map g id) ∘ loom.symm
  inj' := loom.injective.comp ((f.injective.sumMap
    (g.injective.prodMap Function.injective_id)).comp loom.symm.injective)

set_option backward.isDefEq.respectTransparency.types false in
theorem cell_rewire (i j) :
    (cell i j).trans (rewire f g) = cell (f i) (g j) := by
  ext (_|k) <;> simp [rewire,row,col]

theorem disjoint_rewire {f g f' g' : ℕ ↪ ℕ}
    (hf : Disjoint (Set.range f) (Set.range f')) (hg : Disjoint (Set.range g) (Set.range g')) :
    Disjoint (Set.range (rewire f g)) (Set.range (rewire f' g')) := by
  rw [Set.disjoint_left] at *
  rintro _ ⟨m,rfl⟩ ⟨n,h⟩
  change loom (Sum.map _ _ (loom.symm n)) = loom (Sum.map _ _ (loom.symm m)) at h
  replace h := loom.injective h
  revert h
  rcases loom.symm m with (i|⟨i,_⟩) <;> rcases loom.symm n with (j|⟨j,_⟩) <;> intro h
  · exact hf ⟨i,rfl⟩ ⟨j,Sum.inl.inj h⟩
  · cases h
  · cases h
  · exact hg ⟨i,rfl⟩ ⟨j,(Prod.mk.inj (Sum.inr.inj h)).1⟩

theorem change_square {f g : ℕ ↪ ℕ} (c : ℕ) (hne : f c ≠ g c)
    (he : ∀ i ≠ c, f i = g i) :
    ∃ a b : ℕ ↪ ℕ, f.trans a = b.trans (cell 0 0) ∧ g.trans a = b.trans (cell 1 0) := by
  let a := fun i => if i=f c then row 0 else if i=g c then row 1 else col 0 i
  let b := fun i => if i=c then 0 else f i+1

  have hc (i j) : row i ≠ col 0 j := fun h => apart i 0 ⟨_,h.symm⟩
  have ha : Function.Injective a := by
    intro i j
    unfold a
    split_ifs <;> simp [*,Ne.symm (hc _ _)]
  have hb : Function.Injective b := by
    intro i j
    unfold b
    split_ifs <;> simp [*]
  refine ⟨⟨a,ha⟩,⟨b,hb⟩,?_,?_⟩
  · ext i
    change a (f i) = cell 0 0 (b i)
    by_cases h : i=c
    · simp [h,a,b]
    · have h' : f i ≠ g c := by rw [he i h]; simpa
      simp [h,h',a,b]
  · ext i
    change a (g i) = cell 1 0 (b i)
    by_cases h : i=c
    · simp [h,a,b,hne.symm]
    · rw [← he i h]
      have h' : f i ≠ g c := by rw [he i h]; simpa
      simp [h,h',a,b]

end Grid

end OAI.Probability.Langlands.Amal
