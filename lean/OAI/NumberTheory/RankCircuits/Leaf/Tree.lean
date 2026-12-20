module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Leaf

/-- Shape of a dyadic word: list of weights for the right branch,
root first. -/
inductive Tree
  | nil
  | cons (w : Set.Icc (0:ℝ) 1) (tail : Tree)

namespace Tree

def depth : Tree → ℕ
  | nil => 0
  | cons _ t => t.depth + 1

def size (t : Tree) : ℕ := 2 ^ t.depth

@[simp] theorem size_nil : size nil = 1 := rfl
@[simp] theorem size_cons (w t) : size (cons w t) = 2 * t.size := pow_succ' ..

/-- Evaluate the tree with a given binary operation and leaves.
Leaf indices outside [0,size) ignored. -/
def fold {α : Type*} (seg : α → α → ℝ → α) :
    Tree → (ℕ → α) → α
  | nil, f => f 0
  | cons w t, f =>
    seg (fold seg t (fun i => f (2*i)))
      (fold seg t (fun i => f (2*i+1))) w

/-- Expected value under tree weights. -/
def avg (t : Tree) (f : ℕ → ℝ) : ℝ :=
  t.fold (fun a b w => (1-w)*a+w*b) f

@[simp] theorem avg_nil (f) : nil.avg f = f 0 := rfl
theorem avg_cons (w t f) :
    (cons w t).avg f =
      (1-w.1)*t.avg (fun i => f (2*i)) + w.1*t.avg (fun i => f (2*i+1)) := rfl

theorem avg_mono {t : Tree} {f g : ℕ → ℝ}
    (h : ∀ i < t.size, f i ≤ g i) : t.avg f ≤ t.avg g := by
  induction t generalizing f g with
  | nil => exact h 0 (by simp)
  | cons w t ih =>
    rw [size_cons] at h
    rw [avg_cons, avg_cons]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (ih fun i hi => h (2*i) (by omega))
        (sub_nonneg.mpr w.property.2))
      (mul_le_mul_of_nonneg_left (ih fun i hi => h (2*i+1) (by omega))
        w.property.1)

theorem avg_congr {t : Tree} {f g : ℕ → ℝ}
    (h : ∀ i < t.size, f i = g i) : t.avg f = t.avg g :=
  le_antisymm (avg_mono fun i hi => (h i hi).le) (avg_mono fun i hi => (h i hi).ge)

@[simp] theorem avg_const (t : Tree) (c : ℝ) : t.avg (fun _ => c) = c := by
  induction t with
  | nil => rfl
  | cons w t ih => rw [avg_cons, ih]; ring

theorem avg_le {t : Tree} {f : ℕ → ℝ} {c : ℝ}
    (h : ∀ i < t.size, f i ≤ c) : t.avg f ≤ c :=
  (avg_mono h).trans (avg_const _ _).le

theorem le_avg {t : Tree} {f : ℕ → ℝ} {c : ℝ}
    (h : ∀ i < t.size, c ≤ f i) : c ≤ t.avg f :=
  (avg_const _ _).symm.le.trans (avg_mono h)

def append : Tree → Tree → Tree
  | nil, s => s
  | cons w t, s => cons w (append t s)

theorem fold_append {α : Type*} (seg : α → α → ℝ → α)
    (t s : Tree) (f : ℕ → α) :
    (t.append s).fold seg f =
    t.fold seg (fun i => s.fold seg (fun j => f (i+t.size*j))) := by
  induction t generalizing f with
  | nil => simp [append, fold]
  | cons w t ih =>
    simp only [append, fold, ih, size_cons]
    congr 1
    · simp only [mul_add, mul_assoc]
    · simp only [mul_add, mul_assoc, add_right_comm _ _ 1]

theorem avg_append (t s : Tree) (f : ℕ → ℝ) :
    (t.append s).avg f =
    t.avg (fun i => s.avg (fun j => f (i+t.size*j))) :=
  fold_append ..

def replicate (w : Set.Icc (0:ℝ) 1) : ℕ → Tree
  | 0 => nil
  | n+1 => cons w (replicate w n)

def half : Set.Icc (0:ℝ) 1 := ⟨1/2, by constructor <;> norm_num⟩

/-- Uniform averaging shape. -/
def uniform : ℕ → Tree := replicate half

@[simp] theorem depth_replicate (w n) : (replicate w n).depth = n := by
  induction n <;> simp [replicate, depth, *]

@[simp] theorem depth_uniform (n) : (uniform n).depth = n := depth_replicate _ _

theorem avg_uniform (n) (f : ℕ → ℝ) :
    (uniform n).avg f = (∑ i ∈ Finset.range (2^n), f i) / 2^n := by
  have split (f : ℕ → ℝ) (k : ℕ) :
      ∑ i ∈ Finset.range (2*k), f i =
      (∑ i ∈ Finset.range k, f (2*i)) + ∑ i ∈ Finset.range k, f (2*i+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2*(k+1) = 2*k+1+1 by omega]
      simp only [Finset.sum_range_succ]
      rw [ih]; ring
  induction n generalizing f with
  | zero => simp [uniform, replicate]
  | succ n ih =>
    change (cons half (uniform n)).avg f = _
    rw [avg_cons, ih, ih, pow_succ', split, pow_succ']
    simp only [half, div_eq_mul_inv, mul_inv]
    ring

end Tree

end OAI.NumberTheory.RankCircuits.Leaf
