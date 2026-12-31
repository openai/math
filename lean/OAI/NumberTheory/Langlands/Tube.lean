module

public import OAI.NumberTheory.Langlands.Pole
public import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Bounded-pole tube

An element of `Tube B` is specified by its residues through all depths.
Its residue at depth `t`, an element of `Pole B`, shifts down as `t` decreases.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] [Tau C]

def Tube.sub (B : FB C) : AddSubgroup (ℝ → Pole B) where
  carrier := {x | ∀ ⦃s t : ℝ⦄, s ≤ t → Pole.lower (t-s) (x t) = x s}
  zero_mem' := fun _ _ _ => map_zero _
  add_mem' hx hy _ _ h := by
    simp only [Pi.add_apply, map_add, hx h, hy h]
  neg_mem' hx _ _ h := by simp only [Pi.neg_apply, map_neg, hx h]

def Tube (B : FB C) : Type _ := ↥(Tube.sub B)

namespace Tube

instance (B : FB C) : AddCommGroup (Tube B) := by unfold Tube; infer_instance

variable {B D : FB C} {s t : ℝ}

/-- Read the residue at depth t. -/
def eval (t : ℝ) : Tube B →+ Pole B where
  toFun x := x.1 t
  map_zero' := rfl
  map_add' _ _ := rfl

theorem compat (x : Tube B) (h : s ≤ t) : Pole.lower (t-s) (eval t x) = eval s x :=
  x.2 h

@[ext] theorem ext {x y : Tube B} (h : ∀ t, eval t x = eval t y) : x = y :=
  Subtype.ext (funext h)

theorem eval_surjective (t : ℝ) : Function.Surjective (eval (B := B) t) := by
  intro x
  choose g hg using Pole.lower_surjective (B := B) 1
  let y (n : ℕ) : Pole B := Nat.rec x (fun _ => g) n
  -- The induced value at s doesn't depend on the dominating n.
  have step (s : ℝ) {n m : ℕ} (hs : s ≤ t + n) (h : n ≤ m) :
      Pole.lower (t + n - s) (y n) = Pole.lower (t + m - s) (y m) := by
    induction m, h using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      have hn : (n : ℝ) ≤ m := by exact_mod_cast hm
      rw [ih, Nat.cast_succ, show t + ((m:ℝ)+1) - s = (t + m - s) + 1 by ring,
        ← Pole.lower_lower (by linarith) zero_le_one, show y (m+1) = g (y m) from rfl, hg]
  have ex (s : ℝ) : ∃ n : ℕ, s ≤ t + n := by
    obtain ⟨n, hn⟩ := exists_nat_gt (s - t)
    exact ⟨n, by linarith⟩
  choose k hk using ex
  let z (s : ℝ) := Pole.lower (t + k s - s) (y (k s))
  have eq (s : ℝ) (n : ℕ) (h : s ≤ t + n) : z s = Pole.lower (t + n - s) (y n) := by
    rcases le_total (k s) n with h'|h'
    · exact step s (hk s) h'
    · exact (step s h h').symm

  have hm : z ∈ sub B := by
    intro a b hab
    rw [eq b _ (hk b), eq a _ (hab.trans (hk b)), Pole.lower_lower
      (sub_nonneg.mpr hab) (sub_nonneg.mpr (hk b)),
      show b-a + (t+k b-b) = (t+k b-a) by ring]
  refine ⟨⟨z, hm⟩, ?_⟩
  change z t = x
  rw [eq t 0 (by simp), Nat.cast_zero, add_zero, sub_self, Pole.lower_zero]
  rfl

/-- Shift up by depth s. -/
def move (s : ℝ) : Tube B →+ Tube B where
  toFun x := ⟨fun t => eval (t+s) x, by
    intro a b h
    change Pole.lower _ (eval _ x) = eval _ x
    rw [← compat x (add_le_add_left h s), add_sub_add_right_eq_sub]⟩
  map_zero' := ext fun _ => map_zero (eval _)
  map_add' _ _ := ext fun _ => map_add (eval _) _ _

@[simp] theorem eval_move (t s : ℝ) (x : Tube B) :
    eval t (move s x) = eval (t+s) x := rfl

@[simp] theorem move_zero (x : Tube B) : move 0 x = x :=
  ext fun t => by simp

@[simp] theorem move_move (s t : ℝ) (x : Tube B) :
    move s (move t x) = move (s+t) x :=
  ext fun u => by simp [add_assoc]

theorem move_injective (s : ℝ) : Function.Injective (move (B := B) s) := by
  intro x y e
  simpa using congrArg (move (-s)) e

def map (f : Mor B D) : Tube B →+ Tube D where
  toFun x := ⟨fun t => Pole.map f (eval t x), by
    intro a b h
    change Pole.lower _ (Pole.map _ _) = _
    rw [Pole.lower_map, compat x h]⟩
  map_zero' := ext fun s => by change Pole.map f (eval s 0) = 0; simp
  map_add' _ _ := ext fun _ => by
    change Pole.map _ (eval _ (_+_)) = _
    rw [map_add, map_add]
    rfl

@[simp] theorem eval_map (f : Mor B D) (t : ℝ) (x : Tube B) :
    eval t (map f x) = Pole.map f (eval t x) := rfl

theorem map_move (f : Mor B D) (s : ℝ) (x : Tube B) :
    map f (move s x) = move s (map f x) := rfl

@[simp] theorem map_aid (x : Tube B) : map (aid B) x = x :=
  ext fun _ => Pole.map_aid _

@[simp] theorem map_seq {E : FB C} (f : Mor B D) (g : Mor D E) (x : Tube B) :
    map (f ≫ₐ g) x = map g (map f x) :=
  ext fun _ => Pole.map_seq _ _ _

theorem map_tau (hs : 0 ≤ s) (x : Tube B) :
    map (tau s B) x = move (-s) x := by
  ext t
  rw [eval_map, eval_move, ← compat x (show t + -s ≤ t by linarith),
    show t - (t + -s) = s by ring]
  rfl

end Tube
end OAI.NumberTheory.Langlands
