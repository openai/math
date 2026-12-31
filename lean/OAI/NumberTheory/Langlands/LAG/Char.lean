module

public import OAI.NumberTheory.Langlands.LAG.Linear
public import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Closed locus of matrices with no simple eigenvalue
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LAG

open Module

variable {k : Type} [Field k]

section Detect

open Polynomial

/-- Polynomial remainder detecting that there is a simple root. -/
private def detect {R : Type*} [CommRing R] (p : R[X]) : R[X] :=
  ((derivative p) * (derivative p)) %ₘ p

private lemma detect_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {p : R[X]} (hp : p.Monic) : (detect p).map f = detect (p.map f) := by
  unfold detect
  rw [map_modByMonic _ hp, Polynomial.map_mul, derivative_map]

private lemma detect_zero [IsAlgClosed k] [DecidableEq k] {p : k[X]} (hp : p.Monic) :
    detect p = 0 ↔ ¬ ∃ a : k, p.roots.count a = 1 := by
  simp only [detect, modByMonic_eq_zero_iff_dvd hp, count_roots, not_exists]
  constructor
  · rintro ⟨q, he⟩ a ha
    have r : p.IsRoot a := (rootMultiplicity_pos hp.ne_zero).mp (by rw [ha]; exact Nat.one_pos)
    have e : ((derivative p).eval a) * ((derivative p).eval a) = 0 := by
      rw [← eval_mul, he, eval_mul, r.eq_zero, zero_mul]
    have := (one_lt_rootMultiplicity_iff_isRoot hp.ne_zero).mpr ⟨r, mul_self_eq_zero.mp e⟩
    exact (ne_of_gt this) ha
  · intro h
    by_cases hd : derivative p = 0
    · rw [hd, zero_mul]; exact dvd_zero _
    apply (IsAlgClosed.splits p).dvd_of_roots_le_roots hp.ne_zero
    refine Multiset.le_iff_count.mpr fun a => ?_
    rw [count_roots, count_roots, rootMultiplicity_mul (mul_ne_zero hd hd)]
    have := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero p a hd
    specialize h a
    omega

end Detect

section Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {X : Type*} [Coord k X] {f : X → Matrix n n k}

omit [Fintype n] [DecidableEq n] in
private lemma Regular.universal_matrix (hf : Regular k f) :
    ∃ M : Matrix n n (coord k X), ∀ x, M.map (point k x) = f x :=
  ⟨Matrix.of (fun i j => ⟨_, (hf.matrix_elem i j).mem⟩), fun _ => rfl⟩

lemma Regular.matrix_det (hf : Regular k f) :
    Regular k (fun x => (f x).det) := by
  obtain ⟨M, hM⟩ := hf.universal_matrix
  refine (regular_iff_mem.mpr M.det.property).congr fun x => ?_
  rw [← hM]
  exact (point k x).map_det M

private lemma detect_coeff_charpoly_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (M : Matrix n n R) (i : ℕ) :
    f ((detect M.charpoly).coeff i) = (detect (M.map f).charpoly).coeff i := by
  rw [Matrix.charpoly_map, ← detect_map _ M.charpoly_monic, Polynomial.coeff_map]

lemma Regular.zClosed_no_simple_matrix [IsAlgClosed k] [DecidableEq k] (hf : Regular k f) :
    ZClosed k {x | ¬ ∃ a : k, (f x).charpoly.roots.count a = 1} := by
  simp_rw [← detect_zero (Matrix.charpoly_monic _)]
  obtain ⟨M, hM⟩ := hf.universal_matrix
  have reg (i : ℕ) : Regular k (fun x => (detect (f x).charpoly).coeff i) := by
    refine (regular_iff_mem.mpr ((detect M.charpoly).coeff i).property).congr fun x => ?_
    rw [← hM]
    exact detect_coeff_charpoly_map (point k x).toRingHom M i
  intro x hx
  change detect (f x).charpoly = 0
  ext i
  rw [Polynomial.coeff_zero]
  exact hx (reg i).mem fun y (hy : detect (f y).charpoly = 0) => by rw [hy, Polynomial.coeff_zero]

end Matrix

variable {V : Type*} [AddCommGroup V] [Module k V]

lemma regular_toMatrix {n : Type*} [Fintype n] [DecidableEq n] (b : Basis n k V) :
    Regular k (LinearMap.toMatrix b b) :=
  regular_matrix_iff.mpr fun i j => regular_dual
    ((Matrix.entryLinearMap k k i j).comp (LinearMap.toMatrix b b).toLinearMap)

variable (k V) [FiniteDimensional k V]

lemma regular_det : Regular k (fun T : Module.End k V => LinearMap.det T) :=
  (regular_toMatrix (finBasis k V)).matrix_det.congr fun _ => LinearMap.det_toMatrix _ _

lemma zClosed_no_simple [IsAlgClosed k] [DecidableEq k] :
    ZClosed k {T : Module.End k V | ¬ ∃ a : k, T.charpoly.roots.count a = 1} := by
  classical
  simp_rw [LinearMap.charpoly_def]
  exact (regular_toMatrix _).zClosed_no_simple_matrix

end OAI.NumberTheory.Langlands.LAG
