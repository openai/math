module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Henkin.Logic.Syntax

/-!
# Many-sorted contexts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Henkin.Logic

open Effective

universe u

variable {I : Type u} {X Y Z : I → Type u} {Γ Δ : List I} {i : I}

namespace Tup

instance : Unique (Tup X []) := inferInstanceAs (Unique PUnit)

instance [∀ i, Nonempty (X i)] (Γ : List I) : Nonempty (Tup X Γ) := by
  induction Γ <;> unfold Tup <;> infer_instance

@[simp] theorem head_cons (x : X i) (xs : Tup X Γ) : (cons x xs).head = x := rfl
@[simp] theorem tail_cons (x : X i) (xs : Tup X Γ) : (cons x xs).tail = xs := rfl
@[simp] theorem eta (xs : Tup X (i :: Γ)) : cons xs.head xs.tail = xs := rfl

variable (f : ∀ i, X i → Y i) (g : ∀ i, Y i → Z i)

@[simp] theorem map_nil : map f nil = nil := rfl

@[simp] theorem map_cons (x : X i) (xs : Tup X Γ) :
    map f (cons x xs) = cons (f i x) (xs.map f) := rfl

@[simp] theorem head_map (xs : Tup X (i :: Γ)) : (xs.map f).head = f i xs.head := rfl

@[simp] theorem tail_map (xs : Tup X (i :: Γ)) : (xs.map f).tail = xs.tail.map f := rfl

@[simp] theorem nil_append (xs : Tup X Γ) : append nil xs = xs := rfl

@[simp] theorem cons_append (x : X i) (xs : Tup X Γ) (ys : Tup X Δ) :
    (cons x xs).append ys = cons x (xs.append ys) := rfl

@[simp] theorem get_cons_zero (x : X i) (xs : Tup X Γ) :
    (cons x xs).get 0 = x := rfl

@[simp] theorem get_cons_succ (x : X i) (xs : Tup X Γ) (j : Fin Γ.length) :
    (cons x xs).get j.succ = xs.get j := rfl

theorem get_zero (xs : Tup X (i :: Γ)) : xs.get 0 = xs.head := rfl

theorem get_succ (xs : Tup X (i :: Γ)) (j : Fin Γ.length) :
    xs.get j.succ = xs.tail.get j := rfl

@[simp] theorem get_tab (k : (j : Fin Γ.length) → X (Γ.get j)) (j) :
    (tab k).get j = k j := by
  induction Γ with
  | nil => exact Fin.elim0 j
  | cons i Γ ih =>
    rw [tab]
    cases j using Fin.cases with
    | zero => rfl
    | succ j => exact ih (fun l => k l.succ) j

@[simp] theorem tab_get (xs : Tup X Γ) : tab xs.get = xs := by
  induction Γ with
  | nil => rfl
  | cons i Γ ih =>
    change cons xs.head (tab xs.tail.get) = _
    rw [ih, eta]

theorem ext {xs ys : Tup X Γ} (h : ∀ j, xs.get j = ys.get j) : xs = ys := by
  rw [← tab_get xs, funext h, tab_get]

@[simp] theorem get_map (xs : Tup X Γ) (j) : (xs.map f).get j = f _ (xs.get j) := by
  induction Γ with
  | nil => exact Fin.elim0 j
  | cons i Γ ih =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j => exact ih xs.tail j

@[simp] theorem map_id (xs : Tup X Γ) : xs.map (fun _ x => x) = xs := by
  apply ext; simp only [get_map, implies_true]

@[simp] theorem map_map (xs : Tup X Γ) :
    (xs.map f).map g = xs.map (fun i x => g i (f i x)) := by
  apply ext; simp only [get_map, implies_true]

theorem map_tab (k : (j : Fin Γ.length) → X (Γ.get j)) :
    (tab k).map f = tab (fun j => f _ (k j)) := by
  apply ext; simp only [get_map, get_tab, implies_true]

@[simp] theorem map_append (xs : Tup X Γ) (ys : Tup X Δ) :
    (xs.append ys).map f = (xs.map f).append (ys.map f) := by
  induction Γ with
  | nil => rfl
  | cons i Γ ih =>
    exact congrArg (cons (f i xs.head)) (ih xs.tail)

theorem injective_map (h : ∀ i, Function.Injective (f i)) :
    Function.Injective (map (Γ := Γ) f) := by
  intro xs ys e
  apply ext
  intro j
  apply h
  rw [← get_map f, ← get_map f, e]

theorem surjective_map (h : ∀ i, Function.Surjective (f i)) :
    Function.Surjective (map (Γ := Γ) f) := by
  choose s hs using h
  intro ys
  refine ⟨ys.map s, ?_⟩
  apply ext; simp only [get_map, hs, implies_true]

def left : {Γ : List I} → Tup X (Γ ++ Δ) → Tup X Γ
  | [], _ => nil
  | _ :: _, xs => cons (head xs) (left (tail xs))

def right : {Γ : List I} → Tup X (Γ ++ Δ) → Tup X Δ
  | [], xs => xs
  | _ :: _, xs => right (tail xs)

@[simp] theorem left_append (xs : Tup X Γ) (ys : Tup X Δ) : (xs.append ys).left = xs := by
  induction Γ with
  | nil => rfl
  | cons i Γ ih => exact congrArg (cons xs.head) (ih xs.tail)

@[simp] theorem right_append (xs : Tup X Γ) (ys : Tup X Δ) : (xs.append ys).right = ys := by
  induction Γ with
  | nil => rfl
  | cons i Γ ih => exact ih xs.tail

@[simp] theorem append_eta (xs : Tup X (Γ ++ Δ)) : xs.left.append xs.right = xs := by
  induction Γ with
  | nil => rfl
  | cons i Γ ih => exact congrArg (cons (head xs)) (ih (tail xs))

@[simp] theorem left_map (xs : Tup X (Γ ++ Δ)) :
    (xs.map f).left = xs.left.map f := by
  rw [← append_eta xs, map_append, left_append, left_append]

@[simp] theorem right_map (xs : Tup X (Γ ++ Δ)) :
    (xs.map f).right = xs.right.map f := by
  rw [← append_eta xs, map_append, right_append, right_append]

theorem append_inj {xs xs' : Tup X Γ} {ys ys' : Tup X Δ} :
    xs.append ys = xs'.append ys' ↔ xs = xs' ∧ ys = ys' := by
  constructor
  · intro h
    exact ⟨by simpa only [left_append] using congrArg left h,
           by simpa only [right_append] using congrArg right h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

def tabVar (k : ∀ i, Var Γ i → X i) : Tup X Γ := tab (fun j => k _ ⟨j, rfl⟩)

@[simp] theorem get_tabVar (k : ∀ i, Var Γ i → X i) (j) :
    (tabVar k).get j = k _ ⟨j, rfl⟩ :=
  get_tab _ _

@[simp] theorem atVar_mk (xs : Tup X Γ) (j) :
    xs.atVar (Γ.get j) ⟨j, rfl⟩ = xs.get j := rfl

@[simp] theorem atVar_tabVar (k : ∀ i, Var Γ i → X i) : (tabVar k).atVar = k := by
  funext i v
  obtain ⟨j, rfl⟩ := v
  exact get_tabVar k j

@[simp] theorem tabVar_atVar (xs : Tup X Γ) : tabVar xs.atVar = xs :=
  tab_get xs

@[simp] theorem atVar_map (xs : Tup X Γ) :
    (xs.map f).atVar = fun i v => f i (xs.atVar i v) := by
  funext i v
  obtain ⟨j,rfl⟩ := v
  exact get_map f xs j

theorem map_tabVar (k : ∀ i, Var Γ i → X i) :
    (tabVar k).map f = tabVar (fun i v => f i (k i v)) :=
  map_tab f _

theorem ext_atVar {xs ys : Tup X Γ} (h : ∀ i v, xs.atVar i v = ys.atVar i v) :
    xs = ys :=
  ext fun j => h _ ⟨j,rfl⟩

end Tup

theorem Var.ext {a b : Var Γ i} (h : a.ix = b.ix) : a = b := by
  cases a; cases b; cases h; rfl
