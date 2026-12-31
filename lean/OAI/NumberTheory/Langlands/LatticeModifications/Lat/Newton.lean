module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lat.Basic
import OAI.NumberTheory.Langlands.LatticeModifications.JetFil
import Mathlib.Tactic.NoncommRing

/-! # Lifting an idempotent matrix through positive Witt jets -/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lat
open AG

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [ZeroCast R p] [PerfectRing R p]
  {I : Type} [DecidableEq I] [Fintype I]

namespace Newton

abbrev W (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (I : Type) :=
  Matrix I I (WittVector p R)

def cut (l : ℕ) : W p R I →+* Matrix I I (JetRing p l R) :=
  RingHom.mapMatrix JetRing.of

def err {M} [Ring M] (x : M) := x*x - x

def step (x : W p R I) := x + err x * (1 - 2*x)

omit [ZeroCast R p] [PerfectRing R p] in
lemma fixed {l} {x : W p R I} (hx : cut l (err x) = 0) :
    cut l (step x) = cut l x := by
  rw [step,map_add,map_mul,hx,zero_mul,add_zero]

lemma twice {l : ℕ} {x : W p R I} (hx : cut (l+1) x = 0) :
    cut (l+2) (x*x) = 0 := by
  have hd (i j : I) : (p : WittVector p R) ^ (l+1) ∣ x i j :=
    (JetRing.of_eq_zero_iff_dvd ..).mp (Matrix.ext_iff.mpr hx i j)
  apply Matrix.ext; intro i j
  apply (JetRing.of_eq_zero_iff_dvd ..).mpr
  rw [Matrix.mul_apply]
  apply Finset.dvd_sum
  intro k _
  exact dvd_trans (by rw [← pow_add]; exact pow_dvd_pow _ (by omega))
    (mul_dvd_mul (hd i k) (hd k j))

lemma improve {l : ℕ} {x : W p R I} (hx : cut (l+1) (err x) = 0) :
    cut (l+2) (err (step x)) = 0 := by
  rw [show err (step x) = (err x * err x) * (4 * err x - 3) by
        unfold step err; noncomm_ring, map_mul,twice hx,zero_mul]

omit [ZeroCast R p] [PerfectRing R p] in
lemma eq_iff (l) (x y : W p R I) :
    cut l x = cut l y ↔
      ∀ i j k, k < l → (x i j).coeff k = (y i j).coeff k := by
  rw [← Matrix.ext_iff]
  change (∀ i j, JetRing.of (l := l) (x i j) = JetRing.of (y i j) ) ↔ _
  simp [JetRing.of_eq_iff]

lemma limit {l : ℕ} (x : W p R I) (hx : cut (l+1) (err x) = 0) :
    ∃ y, y*y = y ∧ cut (l+1) y = cut (l+1) x := by
  let f (n : ℕ) := step^[n] x
  have fs n : f (n+1) = step (f n) := Function.iterate_succ_apply' ..
  have ef n : cut (l+n+1) (err (f n)) = 0 := by
    induction n with
    | zero => exact hx
    | succ n ih => rw [fs]; exact improve ih
  let y : W p R I := Matrix.of fun i j =>
    WittVector.mk p fun k => (f (k-l) i j).coeff k
  have ey n : cut (l+n+1) y = cut (l+n+1) (f n) := by
    apply (eq_iff ..).mpr; intro i j k hk
    have h : k-l ≤ n := by omega
    clear hk
    induction n, h using Nat.le_induction with
    | base => simp [y]
    | succ n h ih =>
      rw [fs,(eq_iff ..).mp (fixed (ef n)) i j k (by omega)]
      exact ih
  have idem n : cut (l+n+1) (y*y) = cut (l+n+1) y := by
    rw [map_mul,ey,← map_mul]
    exact sub_eq_zero.mp ((_root_.map_sub ..).symm.trans (ef n))
  refine ⟨y, ?_, ey 0⟩
  apply Matrix.ext; intro i j
  exact WittVector.ext fun k => (eq_iff ..).mp (idem k) i j k (by omega)

end Newton

open Newton

omit [ZeroCast R p] [PerfectRing R p] in
lemma cut_one (x y : W p R I) :
    cut 1 x = cut 1 y ↔
      WittVector.constantCoeff.mapMatrix x =
      WittVector.constantCoeff.mapMatrix y := by
  rw [eq_iff,← Matrix.ext_iff]
  exact ⟨fun h i j => h i j 0 (by omega), fun h i j k hk => by
    have hk0 : k = 0 := by omega
    subst k; exact h i j⟩

variable (p)

public lemma lift_idempotent (a : Matrix I I R) (ha : a*a = a) :
    ∃ y : Matrix I I (WittVector p R),
      y*y = y ∧ WittVector.constantCoeff.mapMatrix y = a := by
  let x : W p R I := Matrix.of fun i j => WittVector.mk p fun _ => a i j
  have h : WittVector.constantCoeff.mapMatrix x = a :=
    Matrix.ext fun i j => congrFun (WittVector.coeff_mk p (fun _ => a i j)) 0
  obtain ⟨y,e,ey⟩ := limit (l := 0) x (by
    rw [err,_root_.map_sub,sub_eq_zero,cut_one,map_mul,h,ha])
  exact ⟨y,e,((cut_one ..).mp ey).trans h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Lat
