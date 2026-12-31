module

public import OAI.NumberTheory.Langlands.LatticeModifications.Step.EdgeRaw
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Extract a compatible gauge from a pair by splicing columns.

Given frames on both sides, select the high columns on the source
and low on destination; transport using diagonal or reverse
diagonal on the other side. The divided equations hold. This
gives an equivariant map to the edge group on a principal
neighborhood of the identity pair.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Step

open Gauge
variable {n : ℕ} {E R S : Type} [CommRing R] [CommRing S] (s : Step n E)

def stitch (t : R) (x y : Gauge n E R) : MatFamily n E R :=
  matrix x * s.rev.shrink 0 + s.shrink t * matrix y * s.shrink 0

variable (t : R) (x y : Gauge n E R)

lemma stitch_entry (e i j) :
    s.stitch t x y e i j =
      if s.High e j then matrix x e i j
      else (if s.High e i then t else 1) * matrix y e i j := by
  unfold stitch
  by_cases h : s.High e j <;> simp [shrink, high_rev, h]

lemma across_stitch : s.Across t (s.stitch t x y) (s.rev.stitch t y x) := by
  rw [across_iff_entries]
  intro e i j
  by_cases h : s.High e i <;> by_cases k : s.High e j <;>
    simp [stitch_entry, high_rev, h, k, mul_comm]

lemma stitch_one : s.stitch t 1 1 = 1 := by
  ext e i j
  by_cases he : i = j
  · subst j
    by_cases h : s.High e i <;> simp [stitch_entry, h]
  simp [stitch_entry, Matrix.one_apply_ne he]

lemma map_stitch (f : R →+* S) :
    MatFamily.map f (s.stitch t x y) =
      s.stitch (f t) (Gauge.map f x) (Gauge.map f y) := by
  simp only [stitch, matrix_map, map_add, map_mul, map_shrink, map_zero]

variable {s t}

lemma stitch_cov {a b : Gauge n E R} (h : s.Across t (matrix a) (matrix b)) :
    s.stitch t (a * x) (b * y) = matrix a * s.stitch t x y := by
  simp only [stitch, map_mul, mul_add, ← mul_assoc, h.1.eq]

variable (s t) [Fintype E]

def stitchRatio : R :=
  ∏ e, Matrix.det ((matrix x⁻¹ * s.stitch t x y : MatFamily n E R) e)

private lemma map_ratio (f : R →+* S) :
    f (stitchRatio s t x y) = stitchRatio s (f t) (Gauge.map f x) (Gauge.map f y) := by
  unfold stitchRatio
  rw [map_prod]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [← map_stitch, ← map_inv, matrix_map, ← map_mul]
  exact f.map_det _

private lemma ratio_cov {a b : Gauge n E R} (h : s.Across t (matrix a) (matrix b)) :
    stitchRatio s t (a * x) (b * y) = stitchRatio s t x y := by
  unfold stitchRatio
  rw [stitch_cov x y h, ← mul_assoc, ← map_mul, mul_inv_rev, inv_mul_cancel_right]

lemma stitch_unit (h : IsUnit (stitchRatio s t x y)) (e : E) :
    IsUnit (s.stitch t x y e) := by
  unfold stitchRatio at h
  have he := isUnit_of_dvd_unit (Finset.dvd_prod_of_mem _ (Finset.mem_univ e)) h
  rw [Pi.mul_apply, Matrix.det_mul, IsUnit.mul_iff] at he
  exact (Matrix.isUnit_iff_isUnit_det _).mpr he.2

def spliceDen : R := stitchRatio s t x y * stitchRatio s.rev t y x

lemma spliceDen_one : s.spliceDen t 1 1 = 1 := by
  simp [spliceDen, stitchRatio, stitch_one]

lemma map_spliceDen (f : R →+* S) :
    f (s.spliceDen t x y) = s.spliceDen (f t) (Gauge.map f x) (Gauge.map f y) := by
  rw [spliceDen, map_mul, map_ratio, map_ratio, spliceDen]

variable {s t}

lemma spliceDen_inv {a b : Gauge n E R} (h : s.Across t (matrix a) (matrix b)) :
    s.spliceDen t (a * x) (b * y) = s.spliceDen t x y := by
  rw [spliceDen, ratio_cov _ _ _ _ h, ratio_cov _ _ _ _ (across_rev.mpr h), spliceDen]

def splice (h : IsUnit (s.spliceDen t x y)) : s.Edge t :=
  Edge.mk
    (fun e ↦ (stitch_unit _ _ _ _ (IsUnit.mul_iff.mp h).1 e).unit)
    (fun e ↦ (stitch_unit _ _ _ _ (IsUnit.mul_iff.mp h).2 e).unit)
    (s.across_stitch t x y)

lemma splice_src (h : IsUnit (s.spliceDen t x y)) :
    matrix (Edge.src (splice x y h)) = s.stitch t x y := rfl

lemma splice_dst (h : IsUnit (s.spliceDen t x y)) :
    matrix (Edge.dst (splice x y h)) = s.rev.stitch t y x := rfl

lemma map_splice (f : R →+* S) {u : S} (e : f t = u)
    (h : IsUnit (s.spliceDen t x y)) (h') :
    Edge.map f e (splice x y h) = splice (s := s) (t := u) (Gauge.map f x) (Gauge.map f y) h' := by
  cases e
  exact Edge.ext (matrix_injective (s.map_stitch ..)) (matrix_injective (s.rev.map_stitch ..))

lemma splice_cov (a : s.Edge t) (h : IsUnit (s.spliceDen t x y)) (h') :
    splice (s := s) (t := t) (Edge.src a * x) (Edge.dst a * y) h' = a * splice x y h :=
  Edge.ext (matrix_injective (stitch_cov _ _ (Edge.across a)))
    (matrix_injective (stitch_cov _ _ (across_rev.mpr (Edge.across a))))

end OAI.NumberTheory.Langlands.LatticeModifications.Step
