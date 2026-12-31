module

public import OAI.NumberTheory.Langlands.LatticeModifications.MosaicBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Edge

/-!
# Polygon return matrix test

`test b z x` is the matrix for passage from the endpoint lattice to
the start in the normalized polygon (so it includes the modification
diagonals with z, never its inverse). It is equivariant on the whole
matrix atlas. For testing return we'll use its value modulo z, thus
the specialization of this polynomial expression at z=0.

As input we only use the gauges *before* the steps.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {n : ℕ} {E R S : Type} [CommRing R] [CommRing S]
local notation "Mat" R:max => Matrix (Fin n) (Fin n) R

namespace Step

variable (s : Step n E) (e : E)

open Classical in
/-- Downward-normalized step matrix in this factor. -/
def cut (z : R) : Mat R :=
  if s.factor = e then s.shrink z e else 1

lemma cut_idle (z : R) (h : s.factor ≠ e) : s.cut e z = 1 := ite_eq_right h

lemma map_cut (f : R →+* S) (z : R) :
    f.mapMatrix (s.cut e z) = s.cut e (f z) := by
  unfold cut
  split
  · exact congrFun (s.map_shrink f z) e
  · rw [map_one]

open Gauge (matrix)

variable {s} {z : R} {x y : MatFamily n E R}

lemma Across.idle (h : s.Across z x y) (ne : s.factor ≠ e) : x e = y e := by
  rw [across_iff_entries] at h
  ext i j
  cases hd : s.down
  · simpa [High, hd, Ne.symm ne] using (h e i j).2
  · simpa [High, hd, Ne.symm ne] using (h e i j).1.symm

lemma Across.cut_mul (h : s.Across z x y) : s.cut e z * y e = x e * s.cut e z := by
  rw [cut]
  split
  · exact congrFun h.1 e
  · rename_i ne; rw [h.idle e ne, one_mul, mul_one]

end Step

namespace Polygon

variable {w : List (Step n E)}

abbrev Input (w : List (Step n E)) (R : Type) [CommRing R] :=
  Fin w.length → Gauge n E R

variable (b : Polygon w) (z : R) (x : Input w R) (i : b.Edge) (v : b.Vertex)

/-- Normalized coefficient for this edge. -/
def arrow : Mat R :=
  let c := (b.step i).cut b.factor z
  let g := x (b.edge i) b.factor
  if b.forward then g.val * c else c * (g⁻¹).val

def pre : Mat R := Fin.partialProd (b.arrow z x) v

@[simp] lemma pre_zero : b.pre z x 0 = 1 := Fin.partialProd_zero _

lemma pre_succ : b.pre z x i.succ = b.pre z x i.castSucc * b.arrow z x i :=
  Fin.partialProd_succ ..

def suf : Mat R := Fin.reverseInduction 1 (fun i a => b.arrow z x i * a) v

@[simp] lemma suf_last : b.suf z x (Fin.last _) = 1 := by simp [suf]

lemma suf_cast : b.suf z x i.castSucc = b.arrow z x i * b.suf z x i.succ := by simp [suf]

/-- Return matrix test. -/
def test : Mat R := b.pre z x (Fin.last _)

lemma pre_suf : b.pre z x v * b.suf z x v = b.test z x := by
  induction v using Fin.reverseInduction with
  | last => rw [suf_last, mul_one]; rfl
  | cast i ih => rw [suf_cast, ← mul_assoc, ← pre_succ, ih]

lemma suf_zero : b.suf z x 0 = b.test z x := by simpa using b.pre_suf z x 0

section
variable (f : R →+* S)

def Input.map : Input w S := fun i => Gauge.map f (x i)

lemma map_arrow : f.mapMatrix (b.arrow z x i) = b.arrow (f z) (x.map f) i := by
  simp only [arrow]
  split <;> rw [map_mul, Step.map_cut] <;> rfl

lemma map_pre : f.mapMatrix (b.pre z x v) = b.pre (f z) (x.map f) v := by
  induction v using Fin.induction with
  | zero => rw [pre_zero, pre_zero, map_one]
  | succ i ih => rw [pre_succ, pre_succ, map_mul, ih, map_arrow]

lemma map_suf : f.mapMatrix (b.suf z x v) = b.suf (f z) (x.map f) v := by
  induction v using Fin.reverseInduction with
  | last => rw [suf_last, suf_last, map_one]
  | cast i ih => rw [suf_cast, suf_cast, map_mul, ih, map_arrow]

lemma map_test : f.mapMatrix (b.test z x) = b.test (f z) (x.map f) :=
  b.map_pre ..

end

section Equivariance
open Gauge (matrix)

variable {z x} {y : Input w R} {g : Fin (w.length+1) → Gauge n E R}

/-- y expressed in new frames; frame change g at each vertex. -/
def Input.Related (z : R) (x y : Input w R) (g : Fin (w.length+1) → Gauge n E R) :=
  ∀ i : Fin w.length, ∃ h : Gauge n E R,
    (w.get i).Across z (matrix h) (matrix (g i.succ)) ∧ y i * h = g i.castSucc * x i

variable (hr : Input.Related z x y g)
include hr

lemma relates_arrow :
    b.arrow z y i * matrix (g (b.vertex i.succ)) b.factor =
    matrix (g (b.vertex i.castSucc)) b.factor * b.arrow z x i := by
  obtain ⟨h, ha, he⟩ := hr (b.edge i)
  simp only [arrow, vertex_succ, vertex_castSucc, step]
  split
  · have hm := congrFun (congrArg matrix he) b.factor
    simp only [Units.val_mul, Pi.mul_apply, Gauge.matrix_apply] at hm
    rw [mul_assoc, ha.cut_mul, ← mul_assoc, Gauge.matrix_apply, hm, mul_assoc]
    rfl
  · have hh : (y (b.edge i))⁻¹ * g (b.edge i).castSucc = h * (x (b.edge i))⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, he, mul_inv_cancel_right]
    have hm : ((y (b.edge i) b.factor)⁻¹).val *
        matrix (g (b.edge i).castSucc) b.factor =
        matrix h b.factor * ((x (b.edge i) b.factor)⁻¹).val :=
      congrFun (congrArg matrix hh) b.factor
    rw [mul_assoc, hm, ← mul_assoc, (Step.across_rev.mpr ha).cut_mul, mul_assoc]

lemma relates_pre :
    b.pre z y v * matrix (g (b.vertex v)) b.factor =
    matrix (g (b.vertex 0)) b.factor * b.pre z x v := by
  induction v using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [pre_succ, mul_assoc, b.relates_arrow i hr, ← mul_assoc, ih, mul_assoc, ← pre_succ]

lemma relates_test :
    b.test z y * matrix (g (b.vertex (Fin.last _))) b.factor =
    matrix (g (b.vertex 0)) b.factor * b.test z x :=
  b.relates_pre _ hr

end Equivariance

/-- Vertex attached to the input gauge of edge i (always on the left
in the global word orientation). -/
def corner : b.Vertex := if b.forward then i.castSucc else i.succ

abbrev Delta (w : List (Step n E)) (R : Type) :=
  Fin w.length → MatFamily n E R

/-- Mixed first variation. Tangent gauge convention: left multiplication. -/
def mixed (y : Input w R) : Delta w R →ₗ[R] Mat R :=
  let f (u : Delta w R) := ∑ i : b.Edge,
    b.pre z y (b.corner i) * u (b.edge i) b.factor * b.suf z x (b.corner i)
  let L : Delta w R →ₗ[R] Mat R := {
    toFun := f
    map_add' u v := by simp [f, mul_add, add_mul, Finset.sum_add_distrib]
    map_smul' r u := by simp [f, Finset.smul_sum] }
  if b.forward then L else -L

lemma mixed_apply (y : Input w R) (u : Delta w R) :
    b.mixed z x y u = ∑ i : b.Edge,
      b.pre z y (b.corner i) *
      (if b.forward then u (b.edge i) b.factor else -u (b.edge i) b.factor) *
      b.suf z x (b.corner i) := by
  unfold mixed
  cases b.forward <;> simp

lemma test_sub (y : Input w R) (u : Delta w R)
    (hy : ∀ j, Gauge.matrix (y j) = (1 + u j) * Gauge.matrix (x j)) :
    b.test z y - b.test z x = b.mixed z x y u := by
  let f (v : b.Vertex) := b.pre z y v * b.suf z x v
  have ht : b.test z y - b.test z x = ∑ i : b.Edge, (f i.succ - f i.castSucc) := by
    have ht := (Fin.sum_univ_castSucc f).symm.trans (Fin.sum_univ_succ f)
    have hf : f (Fin.last _) = b.test z y := by simp [f, test]
    have hf' : f 0 = b.test z x := by simp [f, suf_zero]
    rw [hf, hf'] at ht
    rw [Finset.sum_sub_distrib, sub_eq_sub_iff_add_eq_add, add_comm]
    exact ht.trans (add_comm ..)
  rw [ht, mixed_apply]
  apply Finset.sum_congr rfl
  intro i _
  have h : (y (b.edge i) b.factor).val =
      (1 + u (b.edge i) b.factor) * (x (b.edge i) b.factor).val :=
    congrFun (hy _) _
  unfold f
  rw [corner]
  split
  · rename_i hd
    rw [pre_succ, suf_cast]
    simp only [arrow, hd, ↓reduceIte, h, add_mul, mul_add, one_mul, mul_assoc, add_sub_cancel_left]
  · rename_i hd
    have h' : ((x (b.edge i) b.factor)⁻¹).val =
        ((y (b.edge i) b.factor)⁻¹).val * (1 + u (b.edge i) b.factor) := by
      have e := congrArg (fun v =>
        ((y (b.edge i) b.factor)⁻¹).val * v * ((x (b.edge i) b.factor)⁻¹).val) h
      simp only [Units.inv_mul, one_mul] at e
      simpa only [mul_assoc, Units.mul_inv, mul_one] using e
    rw [pre_succ, suf_cast]
    simp only [arrow, ite_eq_right hd, h', add_mul, mul_add, mul_one, mul_assoc, neg_mul, mul_neg]
    rw [← sub_sub, sub_self, zero_sub]

lemma map_mixed (y : Input w R) (u : Delta w R) (f : R →+* S) :
    f.mapMatrix (b.mixed z x y u) =
      b.mixed (f z) (x.map f) (y.map f) (fun j => MatFamily.map f (u j)) := by
  rw [mixed_apply, map_sum, mixed_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, map_mul, map_pre, map_suf]
  split
  · rfl
  · rw [map_neg]; rfl

/-- Linearization of the test on gauge tangents. -/
def jac : Delta w R →ₗ[R] Mat R := b.mixed z x x

end Polygon
end OAI.NumberTheory.Langlands.LatticeModifications
