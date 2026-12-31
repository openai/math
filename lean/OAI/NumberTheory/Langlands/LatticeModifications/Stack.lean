module

public import Mathlib.Data.Fintype.EquivFin

public import OAI.NumberTheory.Langlands.Lab.Pack
public import OAI.NumberTheory.Langlands.LatticeModifications.SupplyBook

/-!
# Label stacks

We assemble physical registers into words by taking
products already in the label kit.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Lab

variable {K : LabelKit} {α : Type} [DecidableEq α] {A B C : Finset α}

abbrev branch (f : α → Lab K) (A : Finset α) : A → Lab K := fun i => f i

abbrev restrictBranch (f : C → Lab K) (h : A ⊆ C) : A → Lab K := fun i => f ⟨i, h i.2⟩

section Splice
variable (h : CatWords A B C) {X Y Z : Lab K} {f : C → Lab K}
  (p : Parts X (restrictBranch f h.left)) (q : Parts Y (restrictBranch f h.right))
  (r : Parts Z f)

/-- Concatenating product coordinates. -/
def spliceParts : Parts (X.prod Y) f where
  get i x :=
    if ha : i.1 ∈ A then p.get ⟨_, ha⟩ x.1
    else q.get ⟨_, by have := i.2; exact ((Finset.mem_union.mp (h.eq.ge this)).resolve_left ha)⟩ x.2
  isMap i := by
    by_cases ha : i.1 ∈ A
    · simp only [dite_eq_left ha]
      exact (p.isMap ⟨i, ha⟩).comp (.fst ..)
    · simp only [dite_eq_right ha]
      exact (q.isMap ⟨i, (Finset.mem_union.mp (h.eq.ge i.2)).resolve_left ha⟩).comp (.snd ..)
  bij := by
    constructor
    · intro x y hxy
      refine Prod.ext (p.eq_of_get_eq fun i => ?_) (q.eq_of_get_eq fun i => ?_)
      · simpa only [dite_eq_left i.2] using congrFun hxy ⟨i, h.left i.2⟩
      · simpa only [dite_eq_right (Finset.disjoint_right.mp h.disj i.2)] using congrFun hxy ⟨i, h.right i.2⟩
    · intro a
      refine ⟨(p.equiv.symm fun i => a ⟨i, h.left i.2⟩, q.equiv.symm fun i => a ⟨i, h.right i.2⟩), funext fun i => ?_⟩
      by_cases ha : i.1 ∈ A
      · simp only [dite_eq_left ha, Parts.get_equiv_symm]
      · simp only [dite_eq_right ha, Parts.get_equiv_symm]

def spliceGate : Gate (X.prod Y) Z :=
  (spliceParts h p q).congrGate r fun _ => .refl _

theorem spliceGate_left (x : X.prod Y) (i : A) :
    r.get ⟨i, h.left i.2⟩ (spliceGate h p q r x) = p.get i x.1 := by
  simp [spliceGate, spliceParts]

theorem spliceGate_right (x : X.prod Y) (i : B) :
    r.get ⟨i, h.right i.2⟩ (spliceGate h p q r x) = q.get i x.2 := by
  simp [spliceGate, spliceParts, Finset.disjoint_right.mp h.disj i.2]

end Splice

def packMerge (h : CatWords A B C) (f : C → Lab K) :
    Gate ((pack (restrictBranch f h.left)).prod (pack (restrictBranch f h.right))) (pack f) :=
  spliceGate h (Parts.pack _) (Parts.pack _) (Parts.pack _)

/-- Label stack. -/
abbrev stack (f : α → Lab K) (A : Finset α) : Lab K :=
  pack (branch f A)

def packNil (f : (∅ : Finset α) → Lab K) : Gate K.unit (pack f) where
  toEquiv := {
    toFun _ := Classical.ofNonempty
    invFun _ := ()
    left_inv _ := rfl
    right_inv _ := (Parts.pack f).eq_of_get_eq fun i => isEmptyElim i
  }
  isMap' := .const ..

namespace stack
variable (f : α → Lab K)

def get (x : stack f A) (i : α) (hi : i ∈ A) : f i :=
  (Parts.pack _).get ⟨i, hi⟩ x

omit [DecidableEq α] in
theorem ext {x y : stack f A} (h : ∀ i hi, get f x i hi = get f y i hi) : x = y :=
  (Parts.pack _).eq_of_get_eq fun i => h i i.2

def merge (h : CatWords A B C) :
    Gate ((stack f A).prod (stack f B)) (stack f C) :=
  packMerge h (branch f C)

theorem get_merge_left (h : CatWords A B C) (x : (stack f A).prod (stack f B)) {i} (hi : i ∈ A) :
    get f (merge f h x) i (h.left hi) = get f x.1 i hi :=
  spliceGate_left h (Parts.pack _) (Parts.pack _) (Parts.pack (branch f C)) x ⟨i, hi⟩

theorem get_merge_right (h : CatWords A B C) (x : (stack f A).prod (stack f B)) {i} (hi : i ∈ B) :
    get f (merge f h x) i (h.right hi) = get f x.2 i hi :=
  spliceGate_right h (Parts.pack _) (Parts.pack _) (Parts.pack (branch f C)) x ⟨i, hi⟩

def unit : Gate K.unit (stack f ∅) := packNil _

/-- Unwrapping a singleton. -/
def single (i : α) : Gate (stack f {i}) (f i) where
  toEquiv := Equiv.ofBijective (fun x => get f x i (by simp)) (by
    constructor
    · intro x y h
      apply ext
      intro j hj
      obtain rfl := Finset.mem_singleton.mp hj
      exact h
    · intro y
      let p := Parts.pack (branch f {i})
      let a (j : ({i} : Finset α)) : f j := cast (by rw [Finset.mem_singleton.mp j.2]) y
      exact ⟨p.equiv.symm a, by simpa only [a, cast_eq] using! p.get_equiv_symm ⟨i, by simp⟩ a⟩)
  isMap' := (Parts.pack (branch f {i})).isMap ⟨i, by simp⟩

end stack
end OAI.NumberTheory.Langlands.LatticeModifications
