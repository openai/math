module

public import OAI.NumberTheory.Langlands.TeichmullerDigits
import Mathlib.RingTheory.WittVector.TeichmullerSeries

/-!
# Witt Frobenius and partial Teichmüller expansions

We use the coefficientwise definition of Witt Frobenius at perfect
rings, also allowing the zero ring unlike some mathlib APIs.
-/

noncomputable section
@[expose] public section

open OAI.NumberTheory.Langlands
open AG

namespace OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime]
variable {R S : Type*} [CommRing R] [CommRing S]

/-- Transport a ring equivalence to Witt rings. -/
def congr (e : R ≃+* S) : WittVector p R ≃+* WittVector p S :=
  RingEquiv.ofRingHom (WittVector.map e.toRingHom) (WittVector.map e.symm.toRingHom)
    (by ext; exact e.apply_symm_apply _) (by ext; exact e.symm_apply_apply _)

@[simp] lemma coeff_congr (e : R ≃+* S) (x : WittVector p R) (i : ℕ) :
    (congr e x).coeff i = e (x.coeff i) := rfl

private def congrHom : (R ≃+* R) →* (WittVector p R ≃+* WittVector p R) where
  toFun := congr
  map_one' := rfl
  map_mul' _ _ := rfl

variable [ZeroCast R p] [PerfectRing R p]

/-- Coefficientwise Witt Frobenius. -/
def frob : WittVector p R ≃+* WittVector p R :=
  congr (pfrobEquiv R p)

lemma frob_zpow (n : ℤ) :
    (frob : WittVector p R ≃+* WittVector p R)^n = congr (pfrobEquiv R p ^ n) :=
  (map_zpow congrHom _ _).symm

@[simp] lemma coeff_frob (x : WittVector p R) (i : ℕ) :
    (frob x).coeff i = x.coeff i ^ p := rfl

@[simp] lemma digit_frob (x : WittVector p R) (i : ℕ) :
    (frob x).digit i = x.digit i ^ p :=
  WittVector.map_digit _ _ _

@[simp] lemma frob_teichmuller (x : R) :
    frob (WittVector.teichmuller p x) = WittVector.teichmuller p (x^p) :=
  WittVector.map_teichmuller _ _ _

@[simp] lemma frob_zpow_teichmuller (x : R) (n : ℤ) :
    (frob ^ n) (WittVector.teichmuller p x) = WittVector.teichmuller p ((pfrobEquiv R p ^ n) x) := by
  rw [frob_zpow]
  exact WittVector.map_teichmuller _ _ _

@[simp] lemma frob_algebraMap (x : ℤ_[p]) :
    frob (algebraMap ℤ_[p] (WittVector p R) x) = algebraMap _ _ x :=
  map_algebraMap _ _

lemma laurent_frob_of (x : WittVector p R) :
    Laurent.frob (Laurent.of x) = Laurent.of (frob x) :=
  Laurent.frob_of x

lemma pfrobEquiv_pow_apply (n : ℕ) (x : R) :
    (pfrobEquiv R p ^ n) x = x ^ p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ, pow_mul, ← ih]; rfl

end OAI.NumberTheory.Langlands.Witt

namespace OAI.NumberTheory.Langlands.WittVector
open _root_.WittVector

open Langlands.Witt
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [PerfectRing R p] [ZeroCast R p]

lemma digit_eq_inv_frob (x : WittVector p R) (i : ℕ) :
    x.digit i = ((pfrobEquiv R p).symm ^ i) (x.coeff i) := by
  have t : (pfrobEquiv R p).symm ^ i = (pfrobEquiv R p ^ i).symm := inv_pow ..
  rw [t, ← digit_pow, ← pfrobEquiv_pow_apply, RingEquiv.symm_apply_apply]

lemma dvd_sub_sum (x : WittVector p R) (n : ℕ) :
    (p : WittVector p R)^n ∣ x -
      ∑ i ∈ Finset.range n, teichmuller p (x.digit i) * (p : WittVector p R)^i := by
  cases subsingleton_or_nontrivial R
  · exact ⟨0, Subsingleton.elim _ _⟩
  have := ZeroCast.charP R p
  cases n with
  | zero => simp
  | succ n =>
    simp_rw [digit_eq_inv_frob]
    rw [show pfrobEquiv R p = _root_.frobeniusEquiv R p from RingEquiv.ext fun _ => rfl,
      show Finset.range (n+1) = Finset.Iic n by ext; simp]
    exact dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff x n

end OAI.NumberTheory.Langlands.WittVector
