import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Abel

/-!
Alexander–Spanier cochains are functions on finite tuples. Alternating deletion and the prism
operator respect local vanishing.
-/

/-!
## Alexander–Spanier cohomology cochain formulas

Point-set arithmetic, for building an Euler characteristic for the surface quantum shift.
-/

namespace OAI.Topology.AlexanderSpanier

noncomputable section
open Function

variable {R X Y W : Type} [Ring R]

abbrev TupleCochain (R X : Type) (n : ℕ) := (Fin n → X) → R

namespace TupleCochain

def first (x : X) {n : ℕ} (p : TupleCochain R X (n+1)) : TupleCochain R X n := fun v => p (Fin.cons x v)

@[simp] lemma first_add {n} (x : X) (p q : TupleCochain R X (n+1)) : first x (p+q) = first x p + first x q := rfl

@[simp] lemma first_sub {n} (x : X) (p q : TupleCochain R X (n+1)) : first x (p-q) = first x p - first x q := rfl

@[simp] lemma first_smul {n} (x : X) (a : R) (p : TupleCochain R X (n+1)) : first x (a • p) = a • first x p := rfl

@[simp] lemma first_zero {n} (x : X) : first (n:=n) x (0 : TupleCochain R X _) = 0 := rfl

omit [Ring R] in
lemma ext_first {n} {p q : TupleCochain R X (n+1)} (h : ∀ x, first x p = first x q) : p=q := by
  funext η; obtain ⟨x, v, rfl⟩ := Fin.exists_cons η; exact congrFun (h x) v

/-- Alternating coboundary. -/
def diff : (n : ℕ) → TupleCochain R X n → TupleCochain R X (n+1)
  | 0, p, v => p (Fin.tail v)
  | n+1,p,v => p (Fin.tail v) - diff n (first (v 0) p) (Fin.tail v)

lemma diff_cons (n) (x : X) (p : TupleCochain R X (n+1)) : first x (diff (n+1) p) = p - diff n (first x p) := by
  funext v; simp [first,diff]

@[simp] lemma diff_add (n) (p q : TupleCochain R X n) : diff n (p+q) = diff n p+diff n q := by
  induction n with
  | zero => rfl
  | succ n ih => apply ext_first; simp only [first_add,diff_cons,ih]; intro; abel

@[simp] lemma diff_sub (n) (p q : TupleCochain R X n) : diff n (p-q) = diff n p-diff n q := by
  induction n with
  | zero => rfl
  | succ n ih => apply ext_first; simp only [first_sub,diff_cons,ih]; intro; abel

/-- View as a linear map. -/
def d (n) : TupleCochain R X n →ₗ[R] TupleCochain R X (n+1) where
  toFun := diff n
  map_add' := diff_add _
  map_smul' a p := by
    induction n with
    | zero => rfl
    | succ n ih => apply ext_first; intro; simp only [first_smul,diff_cons,ih,RingHom.id_apply,smul_sub]

lemma diff_diff (n) (p : TupleCochain R X n) : diff (n+1) (diff n p) = 0 := by
  induction n with
  | zero =>
    apply ext_first; intro x; rw [diff_cons, first_zero, sub_eq_zero]; congr 1
  | succ n ih => apply ext_first; intro; rw [first_zero,diff_cons,diff_cons,diff_sub,ih,sub_zero,sub_self]

def pull (f : X → Y) (n) : TupleCochain R Y n →ₗ[R] TupleCochain R X n where
  toFun p v := p (f ∘ v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma pull_first {n} (f : X → Y) (p : TupleCochain R Y (n+1)) (x) :
    pull f n (first (f x) p) = first x (pull f _ p) := by
  funext v
  change p (Fin.cons (f x) (f ∘ v)) = p (f ∘ Fin.cons x v)
  rw [Fin.comp_cons]

lemma pull_diff (n) (f : X → Y) (p : TupleCochain R Y n) :
    pull f _ (diff n p) = diff n (pull f n p) := by
  induction n with
  | zero => rfl
  | succ n ih => apply ext_first; intro x; rw [← pull_first,diff_cons,map_sub,ih,pull_first,diff_cons]

/-- Usual prism homotopy formula. -/
def prism (f g : X → Y) : (n : ℕ) → TupleCochain R Y (n+1) → TupleCochain R X n
  | 0, _ => 0
  | n+1,p => fun v => pull g (n+1) (first (f (v 0)) p) v - prism f g n (first (f (v 0)) p) (Fin.tail v)

lemma prism_first (n) (f g : X → Y) (x) (p : TupleCochain R Y (n+1+1)) :
    first x (prism f g (n+1) p) = first x (pull g (n+1) (first (f x) p)) - prism f g n (first (f x) p) := by
  funext w; simp [first,prism]

@[simp] lemma prism_sub (n) (f g : X → Y) (p q : TupleCochain R Y (n+1)) :
    prism f g n (p-q) = prism f g n p - prism f g n q := by
  induction n with
  | zero => simp [prism]
  | succ n ih => apply ext_first; simp only [first_sub,prism_first,map_sub,ih]; intro; abel

lemma prism_identity (n) (p : TupleCochain R Y (n+1)) (f g : X → Y) :
    pull g (n+1) p - pull f _ p = prism f g (n+1) (diff (n+1) p) + diff n (prism f g n p) := by
  induction n with
  | zero =>
    apply ext_first; intro x
    rw [first_add, prism_first, diff_cons, map_sub, first_sub, prism]
    change first x (pull g _ p)-first x (pull f _ p) = _ - _ - 0 + 0
    rw [sub_zero, add_zero, ← pull_first f]
    apply congrArg; rw [pull_diff]; funext v; apply congrArg p; simp
    exact Subsingleton.elim ..
  | succ n ih =>
    apply ext_first; intro x
    rw [first_add, first_sub, prism_first, diff_cons, diff_cons, prism_first, map_sub, first_sub,
        pull_diff, diff_cons, prism_sub,
      diff_sub, ← pull_first f, eq_add_of_sub_eq (ih (first (f x) p))]
    abel

-- For estimates near the diagonal.
def ZeroOn {n} (p : TupleCochain R X n) (A : Set X) := ∀ v, (∀ i, v i ∈ A) → p v = 0

namespace ZeroOn
variable {n} {A B : Set X} {p q : TupleCochain R X n}

lemma mono (h : ZeroOn p B) (e : A ⊆ B) : ZeroOn p A := fun v hv => h v (fun i => e (hv i))

lemma add (h : ZeroOn p A) (e : ZeroOn q A) : ZeroOn (p+q) A := fun v hv => by simp [h v hv, e v hv]

lemma sub (h : ZeroOn p A) (e : ZeroOn q A) : ZeroOn (p-q) A := fun v hv => by simp [h v hv, e v hv]

lemma smul (a : R) (h : ZeroOn p A) : ZeroOn (a • p) A := fun v hv => by simp [h v hv]

lemma first {p : TupleCochain R X (n+1)} (h : ZeroOn p A) {x} (hx : x ∈ A) : ZeroOn (p.first x) A := by
  intro v hv; apply h; refine Fin.cases ?_ ?_; simpa using hx; intro i; simpa using hv i

lemma pull (f : X → Y) {p : TupleCochain R Y n} {B} (h : ZeroOn p B) (e : Set.MapsTo f A B) :
    ZeroOn (TupleCochain.pull f n p) A :=
  fun _v hv => h _ (fun i => e (hv i))

lemma diff (h : ZeroOn p A) : ZeroOn (TupleCochain.diff n p) A := by
  induction n with
  | zero => exact fun v _ => h _ (fun i => Fin.elim0 i)
  | succ n ih => exact fun v hv => sub_eq_zero.mpr ((h (Fin.tail v) (fun i => hv i.succ)).trans
      ((ih (h.first (hv 0))) (Fin.tail v) (fun i => hv i.succ)).symm)

lemma prism {p : TupleCochain R Y (n+1)} {B} {f g : X → Y} (h : ZeroOn p B)
    (e : Set.MapsTo f A B) (d : Set.MapsTo g A B) : ZeroOn (TupleCochain.prism f g n p) A := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro v hv; have hp := h.first (e (hv 0))
    exact sub_eq_zero.mpr (((hp.pull g d) v hv).trans ((ih hp) (Fin.tail v)
          (fun i => hv i.succ)).symm)

end ZeroOn
end TupleCochain

end

end OAI.Topology.AlexanderSpanier
