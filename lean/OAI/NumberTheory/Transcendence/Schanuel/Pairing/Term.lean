module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Matrix.Basic

/-!
# Terms for the arithmetic tests

Very lightweight lattice syntax. Because shifts commute with meets and joins,
we store them at the leaves.

Our tests will supply the leaves by acting by polynomial gates on basic wires.
Here we just set up the syntax and the polynomial gates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Pairing

/-- Meet/join terms in shifted atoms. -/
inductive Term (α : Type*) where
  | leaf (a : α) (t : ℝ)
  | sup (u v : Term α)
  | inf (u v : Term α)

namespace Term

variable {α β γ X Y Z : Type*}

@[simp] def size : Term α → ℕ
  | .leaf _ _ => 1
  | .sup u v => u.size + v.size
  | .inf u v => u.size + v.size

theorem size_pos (u : Term α) : 0 < u.size := by
  induction u with
  | leaf => simp
  | sup _ _ a b | inf _ _ a b => simpa using add_pos a b

open Classical in
def support : Term α → Finset α
  | .leaf a _ => {a}
  | .sup u v => u.support ∪ v.support
  | .inf u v => u.support ∪ v.support

@[simp] theorem support_leaf (a : α) (t : ℝ) : support (.leaf a t) = {a} := rfl

@[simp] theorem mem_support_sup {a : α} {u v : Term α} :
    a ∈ (u.sup v).support ↔ a ∈ u.support ∨ a ∈ v.support :=
  open Classical in Finset.mem_union

@[simp] theorem mem_support_inf {a : α} {u v : Term α} :
    a ∈ (u.inf v).support ↔ a ∈ u.support ∨ a ∈ v.support :=
  open Classical in Finset.mem_union

@[simp] def interp [Min X] [Max X] (f : α → X) (shift : ℝ → X → X) : Term α → X
  | .leaf a t => shift t (f a)
  | .sup u v => u.interp f shift ⊔ v.interp f shift
  | .inf u v => u.interp f shift ⊓ v.interp f shift

@[simp] def map (g : α → β) : Term α → Term β
  | .leaf a t => .leaf (g a) t
  | .sup u v => .sup (u.map g) (v.map g)
  | .inf u v => .inf (u.map g) (v.map g)

@[simp] theorem size_map (g : α → β) (u : Term α) : (u.map g).size = u.size := by
  induction u <;> simp [*]

theorem mem_support_map {g : α → β} {u : Term α} {b : β} :
    b ∈ (u.map g).support ↔ ∃ a ∈ u.support, g a = b := by
  induction u <;> simp [*, or_and_right, exists_or, eq_comm]

@[simp] def bump (t : ℝ) : Term α → Term α
  | .leaf a s => .leaf a (s + t)
  | .sup u v => .sup (u.bump t) (v.bump t)
  | .inf u v => .inf (u.bump t) (v.bump t)

/-- Expand a binary operation over a pair of terms. -/
@[simp] def bi (g : α → β → γ) : Term α → Term β → Term γ
  | .leaf a t, v => (v.map (g a)).bump t
  | .sup u v, w => .sup (u.bi g w) (v.bi g w)
  | .inf u v, w => .inf (u.bi g w) (v.bi g w)

section
variable [Min X] [Max X] [Min Y] [Max Y]
  {s : ℝ → X → X} {s' : ℝ → Y → Y}

theorem interp_map (g : α → β) (f : β → X) (u : Term α) :
    (u.map g).interp f s = u.interp (f ∘ g) s := by induction u <;> simp [*]

theorem map_interp {f : α → X} {f' : α → Y} (g : X → Y)
    (mi : ∀ x y, g (x ⊓ y) = g x ⊓ g y)
    (ma : ∀ x y, g (x ⊔ y) = g x ⊔ g y)
    (sh : ∀ t x, g (s t x) = s' t (g x))
    (u : Term α) (h : ∀ a ∈ u.support, g (f a) = f' a) :
    g (u.interp f s) = u.interp f' s' := by
  induction u with
  | leaf a => simp [sh, h a (by simp)]
  | sup u v ihu ihv | inf u v ihu ihv =>
    simp only [interp, mi, ma, ihu (fun a ha => h _ (by simp [ha])), ihv (fun a ha => h _ (by simp [ha]))]

theorem interp_congr {f f' : α → X} (u : Term α)
    (h : ∀ a ∈ u.support, f a = f' a) :
    u.interp f s = u.interp f' s :=
  map_interp (s := s) (s' := s) id (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) u h

theorem interp_bump (f : α → X) (t : ℝ) (u : Term α)
    (mi : ∀ x y, s t (x ⊓ y) = s t x ⊓ s t y)
    (ma : ∀ x y, s t (x ⊔ y) = s t x ⊔ s t y)
    (add : ∀ v x, s (v+t) x = s t (s v x)) :
    (u.bump t).interp f s = s t (u.interp f s) := by induction u <;> simp [*]

end
end Term

/-! ## Polynomial gates -/

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

abbrev PolyGate (X : Type*) [Fintype X] [DecidableEq X] :=
  (Matrix X X (Polynomial ℂ))ˣ

def eval (z : ℂ) : PolyGate X →* (Matrix X X ℂ)ˣ :=
  Units.map (Polynomial.evalRingHom z).mapMatrix.toMonoidHom

theorem eval_mat (z : ℂ) (g : PolyGate X) :
    (eval z g).val = g.val.map (Polynomial.evalRingHom z) := rfl
