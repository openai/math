module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Ring

/-!
# Fractions of functions

Given some ring of scalar-valued functions, consider functions locally
representable as fractions from it, at a specified point. We use this
device repeatedly in regularity proofs.
-/

@[expose] public section

namespace SAV.Projectivize

open Filter

variable {X R K : Type*} [CommRing R] [Field K]

/-- Locally a fraction: `q(x) ≠ 0` and locally `q * f = p`.
Use a filter `l` whose sets contain `x`. -/
def FracAt (φ : R →+* X → K) (x : X) (l : Filter X) (f : X → K) : Prop :=
  ∃ p q, φ q x ≠ 0 ∧ ∀ᶠ y in l, φ q y * f y = φ p y

namespace FracAt

variable {φ : R →+* X → K} {x : X} {l : Filter X} {f g : X → K}

theorem base (a : R) : FracAt φ x l (φ a) := by
  refine ⟨a, 1, by simp, ?_⟩
  simp

theorem congr (hf : FracAt φ x l f) (h : f =ᶠ[l] g) : FracAt φ x l g := by
  obtain ⟨p, q, hq, e⟩ := hf
  refine ⟨p, q, hq, ?_⟩
  filter_upwards [e, h] with y e h
  exact h ▸ e

theorem zero : FracAt φ x l 0 := map_zero φ ▸ base 0

theorem one : FracAt φ x l 1 := map_one φ ▸ base 1

theorem add (hf : FracAt φ x l f) (hg : FracAt φ x l g) :
    FracAt φ x l (f + g) := by
  obtain ⟨p, q, hq, e⟩ := hf
  obtain ⟨r, s, hs, d⟩ := hg
  refine ⟨p*s+q*r, q*s, by simpa using mul_ne_zero hq hs, ?_⟩
  filter_upwards [e, d] with y e d
  simp only [map_add, map_mul, Pi.mul_apply, Pi.add_apply, ← e, ← d]
  ring

theorem mul (hf : FracAt φ x l f) (hg : FracAt φ x l g) :
    FracAt φ x l (f * g) := by
  obtain ⟨p, q, hq, e⟩ := hf
  obtain ⟨r, s, hs, d⟩ := hg
  refine ⟨p*r, q*s, by simpa using mul_ne_zero hq hs, ?_⟩
  filter_upwards [e, d] with y e d
  simp only [map_mul, Pi.mul_apply, ← e, ← d]
  ring

theorem cancel (hx : pure x ≤ l) (hf : FracAt φ x l f) (hf0 : f x ≠ 0)
    (hg : FracAt φ x l (f * g)) : FracAt φ x l g := by
  obtain ⟨p, q, hq, e⟩ := hf
  obtain ⟨r, s, hs, d⟩ := hg
  have hp : φ p x ≠ 0 := (show _ = φ p x from hx e) ▸ mul_ne_zero hq hf0
  refine ⟨q*r, p*s, by simpa using mul_ne_zero hp hs, ?_⟩
  filter_upwards [e, d] with y e d
  simp only [map_mul, Pi.mul_apply, ← e, ← d]
  ring

theorem clear {ι : Type*} [Finite ι] {f : X → ι → K}
    (hf : ∀ i, FracAt φ x l (fun y => f y i)) :
    ∃ (p : ι → R) (q : R), φ q x ≠ 0 ∧ ∀ᶠ y in l, ∀ i, φ q y * f y i = φ (p i) y := by
  classical
  cases nonempty_fintype ι
  choose p q hq e using hf
  refine ⟨fun i => ((Finset.univ.erase i).prod q) * p i, ∏ i, q i, ?_, ?_⟩
  · rw [map_prod, Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hq i
  · refine eventually_all.mpr fun i => ?_
    filter_upwards [e i] with y e
    rw [← Finset.prod_erase_mul _ q (Finset.mem_univ i), map_mul, map_mul, Pi.mul_apply,
        Pi.mul_apply, mul_assoc, e]

end FracAt

open MvPolynomial hiding X

variable {ι : Type*}

/-- Polynomial functions via coordinates. -/
noncomputable def poly (c : X → ι → K) : MvPolynomial ι K →+* X → K :=
  RingHom.pi fun x => eval (c x)

@[simp]
theorem poly_apply (c : X → ι → K) (p : MvPolynomial ι K) (x : X) :
    poly c p x = eval (c x) p := rfl

namespace FracAt

variable {c : X → ι → K} {x : X} {l : Filter X}

theorem const (a : K) : FracAt (poly c) x l (fun _ => a) :=
  (base (C a)).congr (.of_forall fun _ => eval_C _)

theorem var (i : ι) : FracAt (poly c) x l (fun y => c y i) :=
  (base _).congr (.of_forall fun _ => eval_X _)

theorem evals {J : Type*} {d : X → J → K}
    (h : ∀ j, FracAt (poly c) x l (fun y => d y j)) (p : MvPolynomial J K) :
    FracAt (poly c) x l (fun y => eval (d y) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using const a
  | add p q hp hq => simpa only [map_add] using! hp.add hq
  | mul_X p j hp => simpa only [map_mul, eval_X] using! hp.mul (h j)

end FracAt

end SAV.Projectivize
