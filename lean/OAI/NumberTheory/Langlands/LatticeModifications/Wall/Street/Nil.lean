module

public import Mathlib.Algebra.Group.Hom.End
public import OAI.NumberTheory.Langlands.WittFrobenius
import OAI.NumberTheory.Langlands.WittVector.Unit

/-!
# Nilpotence and Lang lifting
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street

open Langlands

/-- At most one lift of a Lang solution across a
locally eventually trivial kernel. -/
theorem lang_unique {G H : Type} [Monoid G]
    (f : G → H) (F : G →* G)
    (hn : ∀ x y, f x = f y → ∃ n : ℕ, F^[n] x = F^[n] y)
    {p x y : G} (hx : F x * p = x) (hy : F y * p = y) (h : f x = f y) :
    x = y := by
  obtain ⟨n, hn⟩ := hn _ _ h
  induction n with
  | zero => exact hn
  | succ n ih =>
    apply ih
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at hn
    rw [← hx, ← hy, iterate_map_mul, iterate_map_mul, hn]

/-- Lift Lang solutions by iterating from any point in the fiber.
Here `h` is forward-invariance of the fiber (Lang downstairs). -/
theorem lang_lift {G H : Type} [Monoid G]
    (f : G → H) (F : G →* G)
    (hn : ∀ x y, f x = f y → ∃ n : ℕ, F^[n] x = F^[n] y)
    (p : G) (z : H)
    (h : ∀ x, f x = z → f (F x * p) = z)
    (hx : ∃ x, f x = z) :
    ∃ y, f y = z ∧ F y * p = y := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨n,hn⟩ := hn _ _ ((h _ hx).trans hx.symm)
  induction n generalizing x with
  | zero => exact ⟨x,hx,hn⟩
  | succ n ih =>
    apply ih (F x * p) (h _ hx)
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at hn
    rw [iterate_map_mul F _ (F _), iterate_map_mul F _ (F x), hn]

section Witt
open Langlands.AG _root_.WittVector Langlands.WittVector Filter

variable {p : ℕ} [hp : Fact p.Prime] {R S T : Type}
  [CommRing R] [CommRing S] [CommRing T]
  [ZeroCast R p] [ZeroCast S p] [PerfectRing R p] [PerfectRing S p]

/-- Frobenius contracts nilpotent thickenings eventually through any bounded
p-precision. Here the thickening is the reduction `R/r → S`; `f` factors
through the quotient of `W(R)` by `([r],p^k)`. -/
theorem witt_nil (r : R) (k : ℕ)
    (g : R →+* S) (hg : ∀ x, g x = 0 → ∃ n : ℕ, r ∣ x^n)
    (f : WittVector p R →+* T)
    (hf : f (teichmuller p r) = 0) (ht : (p : T)^k = 0)
    (x : WittVector p R) (hx : (p : WittVector p S)^k ∣ WittVector.map g x) :
    ∀ᶠ n : ℕ in atTop, f (Witt.frob^[n] x) = 0 := by
  have dg (i : Fin k) : g (x.digit i) = 0 := by
    obtain ⟨a, ha⟩ := hx
    rw [← map_digit g x, ha, mul_comm, digit_mul_pow_of_lt _ i.isLt]
  have df (i : Fin k) : ∀ᶠ n : ℕ in atTop, f (teichmuller p ((Witt.frob^[n] x).digit i)) = 0 := by
    have it (n : ℕ) : (Witt.frob^[n] x).digit i = x.digit i ^ p ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', Witt.digit_frob, ih, pow_succ, pow_mul]
    obtain ⟨b,hb⟩ := hg _ (dg i)
    filter_upwards [eventually_ge_atTop b] with n hn
    rw [it]
    have : b ≤ p^n := hn.trans (Nat.lt_pow_self hp.out.one_lt).le
    obtain ⟨a,ha⟩ := hb.trans (pow_dvd_pow _ this)
    rw [ha, map_mul, map_mul, hf, zero_mul]
  filter_upwards [eventually_all.mpr df] with n hn
  have he := map_dvd f ((Witt.frob^[n] x).dvd_sub_sum k)
  rw [map_pow, map_natCast, ht, zero_dvd_iff, map_sub, map_sum, sub_eq_zero] at he
  rw [he]
  exact Finset.sum_eq_zero fun i hi ↦ by
    rw [map_mul, hn ⟨i, Finset.mem_range.mp hi⟩, zero_mul]

omit [ZeroCast S p] [PerfectRing R p] [PerfectRing S p] in
theorem witt_unit (r : R)
    (g : R →+* S) (hg : ∀ x, g x = 0 → ∃ n : ℕ, r ∣ x^n) (surj : Function.Surjective g)
    (f : WittVector p R →+* T) (hf : f (teichmuller p r) = 0)
    (x : WittVector p R) (hx : IsUnit (g (constantCoeff x))) :
    IsUnit (f x) := by
  obtain ⟨a,ha⟩ := surj (↑(hx.unit⁻¹))
  let y := x * teichmuller p a
  have h : g (constantCoeff (1 - y)) = 0 := by
    have : constantCoeff (teichmuller p a) = a := teichmuller_coeff_zero p a
    simp only [y, map_sub, map_one, map_mul, this, ha]
    exact sub_eq_zero.mpr (hx.unit.mul_inv).symm
  obtain ⟨n,b,hb⟩ := hg _ h
  have hu : IsUnit ((1 - (1 - y)^n) + teichmuller p (r*b)) := by
    rw [isUnit_iff_coeff_zero]
    change IsUnit (constantCoeff ((1 - (1 - y)^n) + teichmuller p (r*b)))
    rw [map_add, map_sub, map_one, map_pow, hb, show constantCoeff (teichmuller p (r*b)) = r*b
      from teichmuller_coeff_zero p (r*b), sub_add_cancel]
    exact isUnit_one
  have hf' := hu.map f
  rw [map_add, map_mul (teichmuller p), map_mul, hf, zero_mul, add_zero] at hf'
  apply isUnit_of_dvd_unit _ hf'
  apply map_dvd
  refine (dvd_mul_right x (teichmuller p a)).trans ?_
  simpa using sub_dvd_pow_sub_pow 1 (1 - y) n


end Witt

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
