module

public import Mathlib.Data.Tree.Basic
public import OAI.NumberTheory.Transcendence.Eff.Finite
public import OAI.NumberTheory.Transcendence.Eff.MoreTools

/-!
# Effective model of a Horn theory

Setup for building an effective model with a morphism to any other model.

* `Structure ι α`: many-sorted signature.
* `Atom`, `Clause`: ground atoms and definite Horn clauses.
* `weakInitial`: task of producing an effective weakly initial
  model for a semantic theory.
* `axiomatize`: task of compiling the semantic theory to an
  r.e. set of clauses.

Key lemma `weakInitial_of_axiomatize` by constructing a term model.
For our applications we'll discharge `axiomatize` via syntax-directed
lemmas.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Horn

open Function

/-! ## Binary trees -/

section
variable {α : Type*}

def serial : BinaryTree α → List (Option α)
  | .nil => [none]
  | .node a l r => some a :: serial l ++ serial r

def grow (a : Option α) (s : List (BinaryTree α)) : List (BinaryTree α) :=
  a.elim (.nil :: s)
    (fun x => .node x (s.headD .nil) (s.tail.headD .nil) :: s.tail.tail)

def readTree (l : List (Option α)) : BinaryTree α :=
  (l.foldr grow []).headD .nil

lemma readTree_serial (t : BinaryTree α) : readTree (serial t) = t := by
  suffices ∀ s, (serial t).foldr grow s = t :: s by rw [readTree, this]; rfl
  induction t with
  | nil => intro; rfl
  | node a l r ih jh =>
    intro s
    rw [serial, List.foldr_append, List.foldr_cons, ih, jh]
    rfl

scoped instance repBinaryTree [ERep α] : ERep (BinaryTree α) :=
  .via serial

end

@[scoped effect] lemma can_serial :
    Can (ALL (α : Type*) [ERep α], INPUT t : BinaryTree α, getE (serial t)) := by
  eff_intro' α (t,h)
  eff_apply h

@[scoped effect] lemma can_nil :
    Can (ALL (α : Type*) [ERep α], getE (.nil : BinaryTree α)) := by
  eff_intro' α
  eff_change getE ([none] : List (Option α))
  eff

@[scoped effect] lemma can_node :
    Can (ALL (α : Type*) [ERep α], getE (@BinaryTree.node α)) := by
  eff_intro' α a l r
  eff_change getE (some a :: serial l ++ serial r)
  eff

@[scoped effect] lemma can_tree_semiEq :
    Can (ALL (α : Type*) [ERep α], semiEqE α ⟶ₑ semiEqE (BinaryTree α)) := by
  eff_intro' α x y
  rw [← (Function.LeftInverse.injective readTree_serial).eq_iff]
  eff

@[scoped effect] lemma can_tree_enum :
    Can (ALL (α : Type*) [ERep α], enumerate α ⟶ₑ enumerate (BinaryTree α)) := by
  eff_intro' α
  eff_apply can_enum_surj (List (Option α)) (BinaryTree α) readTree
    (fun t => ⟨_, readTree_serial t⟩)
  · eff
  · unfold readTree grow
    eff

/-! ## Language

Sorts indexed by ι. Each sort has a constant. Labels in α. For
each label and pair of sorts there is an operation taking two
arguments in the first sort, with output in the second sort. For
each label and sort there's a binary relation.
-/

structure Structure (ι α : Type) where
  X : ι → Type
  z (i : ι) : X i
  op (i j : ι) (a : α) : X i → X i → X j
  rel (i : ι) (a : α) : X i → X i → Prop

abbrev Term (ι α : Type) := BinaryTree (ι × α)

/-- Sort, optional relation label, two terms. No label means equality. -/
abbrev Atom (ι α : Type) := ι × Option α × Term ι α × Term ι α

abbrev Clause (ι α : Type) := List (Atom ι α) × Atom ι α

variable {ι α : Type}

namespace Structure

variable (M : Structure ι α)

def eval (i : ι) : Term ι α → M.X i
  | .nil => M.z i
  | .node p l r => M.op p.1 i p.2 (eval p.1 l) (eval p.1 r)

def Holds (t : Atom ι α) : Prop :=
  t.2.1.elim Eq (M.rel t.1) (M.eval t.1 t.2.2.1) (M.eval t.1 t.2.2.2)

def Satisfies (r : Clause ι α) : Prop :=
  (∀ x ∈ r.1, M.Holds x) → M.Holds r.2

def Generated : Prop := ∀ i, Surjective (M.eval i)

structure Hom (N : Structure ι α) where
  f (i : ι) : M.X i → N.X i
  map_z i : f i (M.z i) = N.z i
  map_op i j a x y : f j (M.op i j a x y) = N.op i j a (f i x) (f i y)
  map_rel i a x y : M.rel i a x y → N.rel i a (f i x) (f i y)

def WeakInitialFor (P : Structure ι α → Prop) : Prop :=
  P M ∧ ∀ N, P N → Nonempty (M.Hom N)

def data [ERep ι] [ERep α] [∀ i, ERep (M.X i)] : ETask :=
  ((INPUT i, enumerate (M.X i)) ∧ₑ (INPUT i, semiEqE (M.X i))) ∧ₑ
  getE M.z ∧ₑ getE M.op ∧ₑ
  (INPUT (i : ι) (a : α) (x y : M.X i), semi (M.rel i a x y))

end Structure

def weakInitial [ERep ι] [ERep α] (P : Structure ι α → Prop) : ETask :=
  SOME M : Structure ι α, ensureE (M.WeakInitialFor P)
    (SOME e : ∀ i, ERep (M.X i), @Structure.data _ _ M _ _ e)

def Presents (P : Structure ι α → Prop) (R : Clause ι α → Prop) : Prop :=
  (∀ M, P M → ∀ r, R r → M.Satisfies r) ∧
  (∀ M : Structure ι α, M.Generated → (∀ r, R r → M.Satisfies r) → P M)


def alphabet (ι α : Type) [ERep ι] [ERep α] : ETask :=
  enumerate ι ∧ₑ enumerate α ∧ₑ semiEqE ι ∧ₑ semiEqE α

def axiomatize [ERep ι] [ERep α] (P : Structure ι α → Prop) : ETask :=
  SOME R, ensureE (Presents P R) (INPUT r, semi (R r))

/-! ## Term model -/

namespace TermModel

variable (R : Clause ι α → Prop)

/-- Ground clauses, including the equality rules. -/
def Rule (c : Clause ι α) : Prop :=
  R c ∨
  (∃ i x, c = ([], (i, none, x, x))) ∨
  (∃ i a x x' y y', c = ([(i, none, x, x'), (i, none, y, y'), (i, a, x, y)],
    (i, a, x', y'))) ∨
  (∃ i j a x x' y y', c = ([(i, none, x, x'), (i, none, y, y')],
    (j, none, .node (i, a) x y, .node (i, a) x' y')))

def Round : ℕ → Atom ι α → Prop
  | 0, _ => False
  | n+1, t => Round n t ∨ ∃ l, Rule R (l, t) ∧ ∀ s ∈ l, Round n s

def Known (t : Atom ι α) : Prop := ∃ n, Round R n t

lemma mono {t} {n m : ℕ} (h : Round R n t) (e : n ≤ m) : Round R m t := by
  induction e with
  | refl => exact h
  | step _ ih => rw [Round]; exact .inl ih

lemma common {l : List (Atom ι α)} (h : ∀ s ∈ l, Known R s) :
    ∃ n, ∀ s ∈ l, Round R n s := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons s l ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨i, hi⟩ := h.1
    obtain ⟨j, hj⟩ := ih h.2
    exact ⟨max i j, List.forall_mem_cons.mpr
      ⟨mono R hi (le_max_left ..), fun t ht => mono R (hj t ht) (le_max_right ..)⟩⟩

lemma fire {t} (l) (hr : Rule R (l, t)) (h : ∀ s ∈ l, Known R s) : Known R t := by
  obtain ⟨n, hn⟩ := common R h
  exact ⟨n+1, by rw [Round]; exact .inr ⟨l, hr, hn⟩⟩

lemma refl (i x) : Known R (i, none, x, x) :=
  fire R [] (.inr (.inl ⟨_, _, rfl⟩)) (by simp)

lemma transport {i a x x' y y'}
    (hx : Known R (i, none, x, x'))
    (hy : Known R (i, none, y, y'))
    (h : Known R (i, a, x, y)) : Known R (i, a, x', y') :=
  fire R _ (.inr (.inr (.inl ⟨i, a, x, x', y, y', rfl⟩))) (by simp [hx, hy, h])

def eqv (i : ι) : Setoid (Term ι α) :=
  ⟨fun x y => Known R (i, none, x, y),
   refl R i, fun h => transport R h (refl ..) (refl ..), fun h k => transport R (refl ..) k h⟩

def model : Structure ι α where
  X i := Quotient (eqv R i)
  z i := Quotient.mk _ .nil
  op i j a := Quotient.lift₂ (fun x y => Quotient.mk _ (.node (i, a) x y))
    (fun x y x' y' hx hy => Quotient.sound
      (fire R _ (.inr (.inr (.inr ⟨i, j, a, x, x', y, y', rfl⟩))) (by
        simp only [List.forall_mem_cons]
        exact ⟨hx, hy, by simp⟩)))
  rel i a := Quotient.lift₂ (fun x y => Known R (i, some a, x, y))
    (fun _ _ _ _ hx hy => propext ⟨transport R hx hy,
      transport R ((eqv R i).symm hx) ((eqv R i).symm hy)⟩)

lemma eval (i t) : (model R).eval i t = Quotient.mk _ t := by
  induction t generalizing i with
  | nil => rfl
  | node p l r ih jh => rw [Structure.eval, ih, jh]; rfl

lemma holds (t) : (model R).Holds t ↔ Known R t := by
  rcases t with ⟨i, _|a, x, y⟩ <;> simp only [Structure.Holds, eval]
  · exact Quotient.eq
  · rfl

lemma generated : (model R).Generated := by
  intro i x
  obtain ⟨t, rfl⟩ := Quotient.exists_rep x
  exact ⟨t, eval R i t⟩

lemma sat (c) (hc : R c) : (model R).Satisfies c := by
  simp only [Structure.Satisfies, holds]
  exact fire R c.1 (.inl hc)

section
variable {R} {M : Structure ι α}

lemma sound_rules (hm : ∀ c, R c → M.Satisfies c) :
    ∀ c, Rule R c → M.Satisfies c := by
  rintro c (hc|⟨i, x, rfl⟩|⟨i, a, x, x', y, y', rfl⟩|⟨i, j, a, x, x', y, y', rfl⟩)
  · exact hm _ hc
  · exact fun _ => rfl
  · simp only [Structure.Satisfies, Structure.Holds, List.forall_mem_cons, Option.elim_none]
    rintro ⟨hx, hy, h, _⟩
    rwa [← hx, ← hy]
  · simp only [Structure.Satisfies, Structure.Holds, List.forall_mem_cons,
      Option.elim_none, Structure.eval]
    rintro ⟨hx, hy, _⟩
    rw [hx, hy]

lemma sound (hm : ∀ c, R c → M.Satisfies c) {t} (h : Known R t) : M.Holds t := by
  obtain ⟨n, hn⟩ := h
  induction n generalizing t with
  | zero => cases hn
  | succ n ih =>
    rw [Round] at hn
    rcases hn with ht | ⟨l, hl, hp⟩
    · exact ih ht
    · exact sound_rules hm _ hl fun s hs => ih (hp s hs)

def lift (hm : ∀ c, R c → M.Satisfies c) : (model R).Hom M where
  f i := Quotient.lift (M.eval i) fun _ _ h => sound hm h
  map_z _ := rfl
  map_op _ _ _ := Quotient.ind₂ fun _ _ => rfl
  map_rel _ _ := Quotient.ind₂ fun _ _ h => sound hm h

end

lemma initial {P} (h : Presents P R) : (model R).WeakInitialFor P :=
  ⟨h.2 _ (generated R) (sat R), fun _ hm => ⟨lift (h.1 _ hm)⟩⟩

/-! ## Effectivity -/

lemma can_rules :
    Can (ALL (ι α : Type) [ERep ι] [ERep α]
        (R : Clause ι α → Prop),
      alphabet ι α ⟶ₑ (INPUT c, semi (R c)) ⟶ₑ
      INPUT c, semi (Rule R c)) := by
  unfold Rule
  eff

lemma can_known :
    Can (ALL (ι α : Type) [ERep ι] [ERep α]
        (R : Clause ι α → Prop),
      alphabet ι α ⟶ₑ (INPUT c, semi (R c)) ⟶ₑ
      INPUT t, semi (Known R t)) := by
  eff_intro' ι α R
  eff_have : INPUT n t, semi (Round R n t)
  · eff_apply can_nat_induction
    · eff_intro t
      rw [Round]
      eff
    · eff_intro n _ t
      rw [Round]
      eff [can_rules]
  unfold Known
  eff

end TermModel

open TermModel in
lemma weakInitial_of_axiomatize :
    Can (ALL (ι α : Type) [ERep ι] [ERep α] (P : Structure ι α → Prop),
      alphabet ι α ⟶ₑ axiomatize P ⟶ₑ weakInitial P) := by
  eff_intro' ι α P +_ +h
  eff_obtain R hR := h
  let rep (i : ι) : ERep ((model R).X i) := .image ((model R).eval i)
  eff_have hholds : INPUT t, semi ((model R).Holds t)
  · eff_intro t
    rw [holds]
    eff [can_known]
  eff_use model R
  eff_split
  swap
  · exact initial R hR
  eff_use rep
  eff_split
  · eff_split
    · eff_intro i
      eff_apply can_enum_surj _ _ ((model R).eval i) (generated R i)
      · eff
      eff_intro t
      eff_use t
      · eff
      · rfl
    · eff_intro i (x,hx) (y,hy)
      eff_obtain v hv := hx
      eff_obtain w hw := hy
      rw [← hv, ← hw]
      eff_apply hholds (i, none, v, w)
      eff
  eff_split
  · eff_intro i
    eff_use .nil
    · eff
    · rfl
  eff_split
  · eff_intro i j a (x,hx) (y,hy)
    eff_obtain v hv := hx
    eff_obtain w hw := hy
    eff_use .node (i, a) v w
    · eff
    · rw [Structure.eval, hv, hw]
  · eff_intro i a (x,hx) (y,hy)
    eff_obtain v hv := hx
    eff_obtain w hw := hy
    rw [← hv, ← hw]
    eff_apply hholds (i, some a, v, w)
    eff

end OAI.NumberTheory.Transcendence.Effective.Horn
