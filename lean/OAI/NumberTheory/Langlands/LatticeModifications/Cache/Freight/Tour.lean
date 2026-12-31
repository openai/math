module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Carry

/-! Formal nonempty zigzags. Predicate and category folds. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

open _root_.CategoryTheory

variable {X Y : Type}

/-- Free nonempty path syntax. -/
inductive Tour (E : X → X → Type) : X → X → Type
  | atom {x y} (e : E x y) : Tour E x y
  | symm {x y} (a : Tour E x y) : Tour E y x
  | trans {x y z} (a : Tour E x y) (b : Tour E y z) : Tour E x z

namespace Tour
variable {E : X → X → Type} {D : Y → Y → Type}
variable {x y : X}

abbrev License (E : X → X → Type) := ∀ {x y}, E x y → Prop

def All {x y} (s : Tour E x y) (P : License E) : Prop :=
  match s with
  | atom e => P e
  | symm a => a.All P
  | trans a b => a.All P ∧ b.All P

variable {P Q : License E} {s : Tour E x y}

theorem all_true (s : Tour E x y) : s.All (fun _ => True) := by
  induction s <;> simp_all [All]

theorem All.mono (h : s.All P) (k : ∀ {x y} (e : E x y), P e → Q e) : s.All Q := by
  induction s with
  | atom e => exact k e h
  | symm _ ih => exact ih h
  | trans _ _ ih jh => exact ⟨ih h.1, jh h.2⟩

theorem All.and (h : s.All P) (k : s.All Q) : s.All (fun e => P e ∧ Q e) := by
  induction s <;> simp_all [All]

theorem all_of (s : Tour E x y) (h : ∀ {x y} (e : E x y), P e) : s.All P :=
  (all_true s).mono fun e _ => h e

abbrev Nodes (s : Tour E x y) (R : X → Prop) := s.All (fun {x y} _ => R x ∧ R y)

theorem Nodes.ends {R} (h : s.Nodes R) : R x ∧ R y := by
  induction s with
  | atom => exact h
  | symm _ ih => exact (ih h).symm
  | trans _ _ ih jh => exact ⟨(ih h.1).1, (jh h.2).2⟩

theorem all_eventually {T : Type} (l : Filter T) (s : Tour E x y)
    (P : T → License E) :
    s.All (fun e => ∀ᶠ t in l, P t e) ↔ ∀ᶠ t in l, s.All (P t) := by
  induction s with
  | atom => exact Iff.rfl
  | symm _ ih => exact ih
  | trans _ _ ih jh => exact (and_congr ih jh).trans eventually_and.symm

structure View (E : X → X → Type) (D : Y → Y → Type) where
  obj : X → Y
  edge {x y : X} : E x y → D (obj x) (obj y)

def map {x y} (s : Tour E x y) (m : View E D) : Tour D (m.obj x) (m.obj y) :=
  match s with
  | atom e => atom (m.edge e)
  | symm a => symm (a.map m)
  | trans a b => trans (a.map m) (b.map m)

theorem all_map (s : Tour E x y) (m : View E D) (P : License D) :
    (s.map m).All P ↔ s.All (fun e => P (m.edge e)) := by
  induction s <;> simp_all [All, map]

variable {C : Type} [Category.{0} C]

abbrev Model (E : X → X → Type) (C : Type) [Category.{0} C] := View E (fun x y : C => x ⟶ y)

abbrev Valid (s : Tour E x y) (m : Model E C) :=
  s.All fun e => IsIso (m.edge e)

def eval {x y} (s : Tour E x y) (m : Model E C) (h : s.Valid m) : m.obj x ≅ m.obj y :=
  match s with
  | atom e =>
    have : IsIso (m.edge e) := h
    asIso (m.edge e)
  | symm a => (a.eval m h).symm
  | trans a b => a.eval m h.1 ≪≫ b.eval m h.2

theorem carry (s : Tour E x y) (m n : Model E C) (hm : s.Valid m) (hn : s.Valid n)
    (f : ∀ x, m.obj x ⟶ n.obj x)
    (h : s.All fun {x y} e => f x ≫ n.edge e = m.edge e ≫ f y) :
    Carry (s.eval m hm) (s.eval n hn) (f x) (f y) := by
  induction s with
  | atom => exact h
  | symm _ ih => exact (ih hm hn h).symm
  | trans _ _ ih jh => exact (ih hm.1 hn.1 h.1).trans (jh hm.2 hn.2 h.2)

variable {W : Type} {F : W → W → Type}

abbrev View.comp (m : View E D) (n : View D F) : View E F where
  obj x := n.obj (m.obj x)
  edge e := n.edge (m.edge e)

theorem valid_map (s : Tour E x y) (m : View E D) (n : Model D C) :
    (s.map m).Valid n ↔ s.Valid (m.comp n) :=
  s.all_map ..

theorem eval_map (s : Tour E x y) (m : View E D) (n : Model D C)
    (h : (s.map m).Valid n) :
    (s.map m).eval n h = s.eval (m.comp n) ((s.valid_map m n).mp h) := by
  induction s with
  | atom => rfl
  | symm _ ih => exact congrArg Iso.symm (ih h)
  | trans _ _ ih jh => exact congrArg₂ Iso.trans (ih h.1) (jh h.2)

theorem carry_map (s : Tour E x y) (i : View E D) (j : View E F)
    (m : Model D C) (n : Model F C)
    (hm : (s.map i).Valid m) (hn : (s.map j).Valid n)
    (f : ∀ x, m.obj (i.obj x) ⟶ n.obj (j.obj x))
    (h : s.All fun {x y} e => f x ≫ n.edge (j.edge e) = m.edge (i.edge e) ≫ f y) :
    Carry ((s.map i).eval m hm) ((s.map j).eval n hn) (f x) (f y) := by
  rw [s.eval_map, s.eval_map]
  exact s.carry (i.comp m) (j.comp n) ((s.valid_map ..).mp hm) ((s.valid_map ..).mp hn) f h

