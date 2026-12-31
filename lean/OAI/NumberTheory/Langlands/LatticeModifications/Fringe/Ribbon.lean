module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Order.Fin.Basic

/-!
# Unit ribbons over various lattices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

variable {α β γ : Type*} {D : α → α → Prop} {E : β → β → Prop}
  {d : ℕ}

/-- A directed path of fixed length. -/
@[ext (iff := false)]
structure Ribbon (D : α → α → Prop) (d : ℕ) where
  v : Fin (d+1) → α
  step (i : Fin d) : D (v i.castSucc) (v i.succ)

namespace Ribbon

@[ext (iff := false)]
lemma ext_v {x y : Ribbon D d} (h : ∀ i, x.v i = y.v i) : x = y :=
  Ribbon.ext (funext h)

def map (x : Ribbon D d) (f : α → β) (hf : ∀ a b, D a b → E (f a) (f b)) :
    Ribbon E d where
  v := f ∘ x.v
  step i := hf _ _ (x.step i)

@[simp] lemma map_v (x : Ribbon D d) (f : α → β) (hf : ∀ a b, D a b → E (f a) (f b)) (i) :
    (x.map f hf).v i = f (x.v i) := rfl

def refl (D : α → α → Prop) (a : α) : Ribbon D 0 where
  v _ := a
  step i := Fin.elim0 i

@[simp] lemma refl_v (a : α) (i) : (refl D a).v i = a := rfl

def cons (x : Ribbon D d) (a) (ha : D a (x.v 0)) : Ribbon D (d+1) where
  v := Fin.cons a x.v
  step i := by
    cases i using Fin.cases
    · exact ha
    · rename_i j
      simpa [← Fin.succ_castSucc] using x.step j

@[simp] lemma cons_zero (x : Ribbon D d) (a ha) : (x.cons a ha).v 0 = a := rfl

@[simp] lemma cons_succ (x : Ribbon D d) (a ha) (i) :
    (x.cons a ha).v i.succ = x.v i := by simp [cons]

@[simp] lemma cons_last (x : Ribbon D d) (a ha) :
    (x.cons a ha).v (Fin.last _) = x.v (Fin.last _) :=
  x.cons_succ a ha (Fin.last d)

def tail (x : Ribbon D (d+1)) : Ribbon D d where
  v i := x.v i.succ
  step i := x.step i.succ

@[simp] lemma tail_v (x : Ribbon D (d+1)) (i) : x.tail.v i = x.v i.succ := rfl

@[simp] lemma tail_cons (x : Ribbon D d) (a ha) : (x.cons a ha).tail = x := by ext; simp

set_option backward.isDefEq.respectTransparency.types false in
@[simp] lemma cons_tail (x : Ribbon D (d+1)) :
    x.tail.cons (x.v 0) (x.step 0) = x := by
  apply ext_v
  intro i
  cases i using Fin.cases <;> simp

lemma anti [Preorder α] (x : Ribbon D d) (h : ∀ a b, D a b → b ≤ a) : Antitone x.v :=
  Fin.antitone_iff_succ_le.mpr fun i => h _ _ (x.step i)

end Ribbon

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
