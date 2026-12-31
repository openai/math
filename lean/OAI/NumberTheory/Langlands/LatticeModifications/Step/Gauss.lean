module

public import OAI.NumberTheory.Langlands.LatticeModifications.Step.EdgeRaw

/-!
# Gauss coordinates

For a gauge in the big cell, decomposition upper-unipotent times lower-block.
Used at a panel with a fixed reference frame.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Step
open Gauge (matrix)

variable {n : ℕ} {E R S : Type} [CommRing R] [CommRing S] (s : Step n E)

/-- Lower-block triangular subgroup. -/
def lower : Subgroup (Gauge n E R) :=
  (Edge.src (s := s) (t := (0 : R))).range

lemma mem_lower (x : Gauge n E R) : x ∈ s.lower ↔
    ∀ i : s.UpperIdx, matrix x s.factor i.1 i.2 = 0 := by
  show (∃ u : s.Edge (0 : R), Edge.src u = x) ↔ _
  simp only [Edge.exists_src_iff, zero_dvd_iff]

lemma map_mem_lower (f : R →+* S) {x} (hx : x ∈ s.lower) : Gauge.map f x ∈ s.lower := by
  rw [mem_lower] at *
  intro i
  rw [Gauge.matrix_map, MatFamily.map_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    hx i, map_zero]

lemma exists_edge_of_mem_lower (t : R) {x} (hx : x ∈ s.lower) :
    ∃ u : s.Edge t, Edge.src u = x := by
  rw [Edge.exists_src_iff]
  intro i
  rw [(s.mem_lower _).mp hx i]
  exact dvd_zero _

def lowRows (x : Gauge n E R) : MatFamily n E R :=
  fun e => Matrix.of fun i j => if s.High e i then (1 : Matrix _ _ R) i j else matrix x e i j

lemma map_lowRows (f : R →+* S) (x) :
    MatFamily.map f (s.lowRows x) = s.lowRows (Gauge.map f x) := by
  ext e i j
  simp [lowRows, Matrix.one_apply, MatFamily.map_apply, RingHom.mapMatrix_apply,
    apply_ite f]

/-- Low-by-low block is invertible. -/
def Pivot (x : Gauge n E R) : Prop := IsUnit (s.lowRows x)

lemma Pivot.map {s : Step n E} {x} (h : s.Pivot x) (f : R →+* S) :
    s.Pivot (Gauge.map f x) := by
  rw [Pivot, ← map_lowRows]
  exact IsUnit.map (MatFamily.map f) h

lemma pivot_map_iff {f : R →+* S} (hf : IsLocalHom f) (x) :
    s.Pivot (Gauge.map f x) ↔ s.Pivot x := by
  simp only [Pivot, ← map_lowRows, isUnit_map hf]

lemma pivot_one : s.Pivot (1 : Gauge n E R) := by
  have h : s.lowRows (1 : Gauge n E R) = 1 := by
    ext
    simp [lowRows]
  rw [Pivot, h]
  exact isUnit_one

private lemma low_trick (y : Gauge n E R)
    (hy : ∀ e i, ¬ s.High e i → ∀ j, matrix y e i j = (1 : Matrix _ _ R) i j) :
    ∃ z, (s.upper z)⁻¹ * y ∈ s.lower := by
  let z : s.UpperIdx → R := fun i => matrix y s.factor i.1 i.2
  have aux : s.off (-z) * matrix y = s.off (-z) * (1 : MatFamily n E R) := by
    ext e i j
    simp only [Pi.mul_apply, Pi.one_apply, Matrix.mul_apply] -- don't reduce right
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : s.High e k
    · simp [off, h]
    rw [hy e k h j]
  refine ⟨z, (s.mem_lower _).mpr ?_⟩
  rw [map_mul, ← upper_neg, matrix_upper, add_mul, aux, mul_one, one_mul]
  intro i
  rw [Pi.add_apply, Matrix.add_apply, off_apply]
  exact add_neg_cancel _

lemma exists_gauss (x : Gauge n E R) (hx : s.Pivot x) :
    ∃ z, (s.upper z)⁻¹ * x ∈ s.lower := by
  obtain ⟨b, hb⟩ := exists_gauge hx
  have hl : b ∈ s.lower := by
    rw [mem_lower, hb]
    intro i
    have hne : i.1.val ≠ i.2.val := fun h => i.2.property (h ▸ i.1.property)
    simp [lowRows, i.1.property, hne]
  have hy (e i) (hi : ¬ s.High e i) (j) :
      matrix (x * b⁻¹) e i j = (1 : Matrix _ _ R) i j := by
    rw [map_mul]
    conv_rhs => change (1 : MatFamily n E R) e i j
    rw [← Gauge.matrix_mul_matrix_inv b]
    simp only [Pi.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [hb, lowRows, Matrix.of_apply, ite_eq_right hi]
  obtain ⟨z, hz⟩ := low_trick s (x * b⁻¹) hy
  exact ⟨z, by simpa only [mul_assoc, inv_mul_cancel, mul_one] using s.lower.mul_mem hz hl⟩

lemma gauss_unique (x : Gauge n E R) {z w}
    (hz : (s.upper z)⁻¹ * x ∈ s.lower) (hw : (s.upper w)⁻¹ * x ∈ s.lower) : z = w := by
  have h := s.lower.mul_mem hz (s.lower.inv_mem hw)
  rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, ← upper_neg, ← upper_add,
    mem_lower] at h
  apply neg_add_eq_zero.mp
  funext i
  rw [← s.upper_entry (-z + w) i]
  exact h i

/-- Gauss coefficients; use where `Pivot`. -/
def gauss (x : Gauge n E R) : s.UpperIdx → R := by
  classical
  exact if h : ∃ z, (s.upper z)⁻¹ * x ∈ s.lower then h.choose else 0

lemma gauss_spec {x : Gauge n E R} (hx : s.Pivot x) :
    (s.upper (s.gauss x))⁻¹ * x ∈ s.lower := by
  have h := s.exists_gauss x hx
  rw [gauss, dite_eq_left h]
  exact h.choose_spec

lemma gauss_eq {x : Gauge n E R} {z} (hz : (s.upper z)⁻¹ * x ∈ s.lower) :
    s.gauss x = z := by
  have h : ∃ z, (s.upper z)⁻¹ * x ∈ s.lower := ⟨_,hz⟩
  rw [gauss, dite_eq_left h]
  exact s.gauss_unique x h.choose_spec hz

lemma gauss_eq_zero {x : Gauge n E R} (hx : x ∈ s.lower) : s.gauss x = 0 :=
  s.gauss_eq (by rw [upper_zero, inv_one, one_mul]; exact hx)

lemma gauss_one : s.gauss (1 : Gauge n E R) = 0 :=
  s.gauss_eq_zero s.lower.one_mem

lemma gauss_map (f : R →+* S) {x} (hx : s.Pivot x) :
    s.gauss (Gauge.map f x) = fun i => f (s.gauss x i) :=
  s.gauss_eq (by rw [← map_upper, ← map_inv, ← map_mul]
                 exact s.map_mem_lower f (s.gauss_spec hx))

lemma exists_edge_gauss {x : Gauge n E R} (hx : s.Pivot x) (t : R) (z) :
    (∃ u : s.Edge t, Edge.src u = (s.upper z)⁻¹ * x) ↔ ∀ i, t ∣ s.gauss x i - z i := by
  let H := (Edge.src (s := s) (t := t)).range
  have hl : (s.upper (s.gauss x))⁻¹ * x ∈ H :=
    s.exists_edge_of_mem_lower t (s.gauss_spec hx)
  have he : (s.upper z)⁻¹ * x =
      s.upper (-z + s.gauss x) * ((s.upper (s.gauss x))⁻¹ * x) := by
    rw [upper_add, upper_neg, mul_assoc, mul_inv_cancel_left]
  change _ ∈ H ↔ _
  rw [he, H.mul_mem_cancel_right hl]
  change (∃ u : s.Edge t, Edge.src u = _) ↔ _
  simp only [Edge.exists_src_iff, upper_entry, Pi.add_apply, Pi.neg_apply,
    sub_eq_neg_add]

end OAI.NumberTheory.Langlands.LatticeModifications.Step
