module

public import Mathlib.Algebra.Field.Basic

public section

namespace OAI.NumberTheory.RankCircuits.Tally

universe u v w
variable {K : Type u} [Field K] {ι : Sort v} {κ : Sort w}

/-- Register `S` as a sum-like operator on a field, linear on `Valid` inputs.

Choose `Valid` and `mass` expressions convenient to expose in tactic results;
e.g., `fun _ => True` and `1` for an everywhere-linear expectation.
Expose instances through the module system.
-/
class Summator (S : (ι → K) → K) where
  Valid : (ι → K) → Prop
  valid_const (x : K) : Valid fun _ => x
  valid_add {f g} : Valid f → Valid g → Valid (fun i => f i + g i)
  valid_mul (x : K) {f} : Valid f → Valid (fun i => x * f i)
  mass : K
  map_const (x : K) : S (fun _ => x) = mass * x
  map_add {f g} : Valid f → Valid g → S (fun i => f i + g i) = S f + S g
  map_mul (x : K) {f} : Valid f → S (fun i => x * f i) = x * S f

variable (S : (ι → K) → K) [Summator S] (R : K → K → Prop)
open Summator (Valid)

/-- For `focus_sum` and `summed`, how to lift a pointwise proof about relation `R`.

`Along` gives an optional feature of lifting from something like an
almost-everywhere proof. Choose `Along`, `Side` expressions convenient to
expose in tactic results; defaults universal quantifier and `True`.
`full := true` for a second variant (for almost-everywhere filters).
-/
class Ascend (S : (ι → K) → K) [Summator S] (R : K → K → Prop) (full : Bool := false) where
  Side : Prop := True
  Along : (ι → Prop) → Prop := fun p => ∀ i, p i
  surely {p} : (∀ i, p i) → Along p := by exact fun h => h
  lift : Side → ∀ {f g}, Valid S f → Valid S g → Along (fun i => R (f i) (g i)) → R (S f) (S g)

/-- Plain congruence if there is no `Ascend S Eq` instance. -/
abbrev ascendEq : Ascend S Eq where
  lift _ {_ _} _ _ h := congrArg S (funext h)

/-- Fubini feature of `focus_sum`: pull the *inner* sum `S` outward through `T`.
Requires `Side` (choose convenient to expose) such as validity of a joint array.
-/
class Exchange (S : (ι → K) → K) [Summator S] (T : (κ → K) → K) where
  Side : (κ → ι → K) → Prop
  swap {f} : Side f → (∀ j, Valid S (f j)) →
    Valid S (fun i => T fun j => f j i) ∧ S (fun i => T fun j => f j i) = T fun j => S (f j)

/-- Basic tally certificate: valid and sums to `x`. -/
structure Sums (f : ι → K) (x : K) : Prop where
  valid : Valid S f
  eq : S f = x

namespace Sums

open Summator

theorem self (f : ι → K) (hf : Valid S f) : Sums S f (S f) := ⟨hf, rfl⟩

theorem constant (x : K) : Sums S (fun _ => x) (mass S * x) :=
  ⟨valid_const x, Summator.map_const x⟩

theorem zero : Sums S (fun _ => 0) 0 := by simpa using constant S 0

theorem mass_one : Sums S (fun _ => 1) (mass S) := by simpa using constant S 1

theorem probability (x : K) (h : mass S = 1) : Sums S (fun _ => x) x := by
  simpa [h] using constant S x

theorem normalized (x : K) (h : mass S ≠ 0) : Sums S (fun _ => x / mass S) x := by
  have c := constant S (x / mass S)
  rw [mul_comm, div_mul_cancel₀ _ h] at c
  exact c

theorem mul_left (c : K) {f x} (hf : Sums S f x) :
    Sums S (fun i => c * f i) (c * x) :=
  ⟨valid_mul c hf.valid, by rw [Summator.map_mul c hf.valid, hf.eq]⟩

theorem mul_right (c : K) {f x} (hf : Sums S f x) :
    Sums S (fun i => f i * c) (x * c) := by
  simpa only [mul_comm c] using mul_left S c hf

theorem div (c : K) {f x} (hf : Sums S f x) :
    Sums S (fun i => f i / c) (x / c) := by
  simpa only [div_eq_mul_inv] using mul_right S c⁻¹ hf

theorem neg {f x} (hf : Sums S f x) :
    Sums S (fun i => - f i) (-x) := by
  simpa only [neg_one_mul] using mul_left S (-1) hf

theorem add {f x g y} (hf : Sums S f x) (hg : Sums S g y) :
    Sums S (fun i => f i + g i) (x + y) :=
  ⟨valid_add hf.valid hg.valid, by rw [Summator.map_add hf.valid hg.valid, hf.eq, hg.eq]⟩

theorem sub {f x g y} (hf : Sums S f x) (hg : Sums S g y) :
    Sums S (fun i => f i - g i) (x - y) := by
  simpa only [sub_eq_add_neg] using add S hf (neg S hg)

theorem exchange (T : (κ → K) → K) [Exchange S T] (f : κ → ι → K) (g : κ → K)
    (h : ∀ j, Sums S (f j) (g j)) (side : Exchange.Side S T f) :
    Sums S (fun i => T fun j => f j i) (T g) := by
  obtain ⟨a, b⟩ := Exchange.swap side fun j => (h j).valid
  exact ⟨a, b.trans <| congrArg T <| funext fun j => (h j).eq⟩

theorem along (full : Bool) [Ascend S R full] {f x g y} (hf : Sums S f x) (hg : Sums S g y)
    (side : Ascend.Side S R full) (p : Ascend.Along S R full fun i => R (f i) (g i)) :
    R x y := by
  rw [← hf.eq, ← hg.eq]
  exact Ascend.lift side hf.valid hg.valid p

theorem pointwise (full : Bool) [Ascend S R full] {f x g y} (hf : Sums S f x) (hg : Sums S g y)
    (side : Ascend.Side S R full) (p : ∀ i, R (f i) (g i)) :
    R x y :=
  along S R full hf hg side (Ascend.surely p)

end Sums


/-- Optional choice of preferred mass expression for tactics. -/
class Display (S : (ι → K) → K) [Summator S] (m : outParam K) : Prop where
  eq_mass : m = Summator.mass S

theorem display_std : Display S (Summator.mass S) := ⟨rfl⟩

namespace Display

variable (m : K) [h : Display S m]

include h

theorem constant (x : K) : Sums S (fun _ => x) (m * x) := by
  rw [h.eq_mass]; exact Sums.constant S x

theorem one : Sums S (fun _ => 1) m := by
  rw [h.eq_mass]; exact Sums.mass_one S

theorem probability (x : K) (hm : m = 1) : Sums S (fun _ => x) x :=
  Sums.probability S x (h.eq_mass.symm.trans hm)

theorem normalized (x : K) (hm : m ≠ 0) : Sums S (fun _ => x / m) x := by
  rw [h.eq_mass] at hm ⊢
  exact Sums.normalized S x hm

end Display

end OAI.NumberTheory.RankCircuits.Tally
