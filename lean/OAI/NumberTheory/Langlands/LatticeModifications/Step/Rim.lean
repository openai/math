module

public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Upper
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Tangent action matrices

Block high/low as in `Edge`. Project conjugation to the strictly upper
block to define the tangent transfer. This is an action of parabolic
edges (tag zero); the matrix itself stays defined even for general
actors. Used e.g. in panel contact and palette gauges (Paper 4).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Step
open Gauge (matrix)
open scoped Matrix

variable {n : ℕ} {E R S : Type} [CommRing R] [CommRing S] (s : Step n E)

/-- Take the upper block. -/
def rimPart (m : MatFamily n E R) : s.UpperIdx → R :=
  fun i => m s.factor i.1 i.2

/-- Tangent transfer, as a column-action matrix. -/
def rim (x : Gauge n E R) : Matrix s.UpperIdx s.UpperIdx R :=
  Matrix.of fun i j => matrix x s.factor i.1 j.1 * matrix x⁻¹ s.factor j.2 i.2

lemma map_rim (f : R →+* S) (x : Gauge n E R) :
    (s.rim x).map f = s.rim (Gauge.map f x) := by
  ext i j
  simp only [rim, Matrix.map_apply, Matrix.of_apply, map_mul,
    ← map_inv, Gauge.matrix_map, MatFamily.map_apply, RingHom.mapMatrix_apply]

lemma rimPart_off (v : s.UpperIdx → R) : s.rimPart (s.off v) = v :=
  funext (off_apply s v)

private lemma trim {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (f : ι → R) (g : {i // p i} → R)
    (h : ∀ i : {i // p i}, f i = g i) (z : ∀ i, ¬ p i → f i = 0) :
    ∑ i, f i = ∑ i, g i := by
  rw [← Fintype.sum_subtype_add_sum_subtype p f]
  rw [Finset.sum_eq_zero (s := Finset.univ (α := {i // ¬ p i}))
    (f := fun i => f i) (fun i _ => z i i.prop), add_zero]
  exact Finset.sum_congr rfl (fun i _ => h i)

private lemma conjugate (x : Gauge n E R) (m : MatFamily n E R)
    (z : ∀ (i : s.UpperIdx) k l, (¬ (s.High s.factor k ∧ ¬ s.High s.factor l)) →
      matrix x s.factor i.1 k * (m s.factor k l * matrix x⁻¹ s.factor l i.2) = 0) :
    s.rimPart (matrix x * m * matrix x⁻¹) = s.rim x *ᵥ s.rimPart m := by
  rw [mul_assoc]
  ext i
  simp only [rimPart, Pi.mul_apply, Matrix.mul_apply, Finset.mul_sum]
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  apply trim
  · intro k
    apply trim
    · intro l
      simp only [rim, rimPart, Matrix.of_apply]
      rw [mul_assoc, mul_comm (m ..)]
    · intro l nl; exact z i k l fun h => nl h.2
  · intro k nk
    exact Finset.sum_eq_zero fun l _ => z i k l fun h => nk h.1

lemma rim_vec (x : Gauge n E R) (v : s.UpperIdx → R) :
    s.rim x *ᵥ v = s.rimPart (matrix x * s.off v * matrix x⁻¹) :=
  (by rw [conjugate, rimPart_off]; intro i k l z; simp [off,z])

lemma rim_one : s.rim (1 : Gauge n E R) = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [rim_vec,map_one,inv_one,map_one,one_mul,mul_one,rimPart_off,Matrix.one_mulVec]

variable {s}

lemma Edge.rim_zero (x : s.Edge (0:R)) {i j : Fin n} (hi : s.High s.factor i)
    (hj : ¬ s.High s.factor j) :
    matrix (Edge.src x) s.factor i j = 0 := by
  have h := (s.across_iff_entries.mp x.across s.factor i j).1
  simpa [hi,hj] using h.symm

lemma Edge.rimPart_conj (x : s.Edge (0:R)) (m : MatFamily n E R) :
    s.rimPart (matrix (Edge.src x) * m * matrix ((Edge.src x)⁻¹)) =
      s.rim (Edge.src x) *ᵥ s.rimPart m := by
  apply conjugate
  intro i k l z
  by_cases hk : s.High s.factor k
  · have hl : s.High s.factor l := by_contra fun hl => z ⟨hk,hl⟩
    rw [← map_inv, Edge.rim_zero x⁻¹ hl i.2.prop, mul_zero, mul_zero]
  rw [x.rim_zero i.1.prop hk, zero_mul]

/-- Multiplicativity requires only the first gauge to be parabolic. -/
lemma Edge.rim_mul (x : s.Edge (0:R)) (y : Gauge n E R) :
    s.rim (Edge.src x * y) = s.rim (Edge.src x) * s.rim y := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [rim_vec, ← Matrix.mulVec_mulVec, rim_vec _ y, ← Edge.rimPart_conj]
  simp only [map_mul, mul_inv_rev, mul_assoc]

variable (s) in
/-- The tangent representation of a parabolic edge. -/
def rimHom : s.Edge (0:R) →* (Matrix s.UpperIdx s.UpperIdx R)ˣ :=
  MonoidHom.toHomUnits
    { toFun x := s.rim (Edge.src x)
      map_one' := by rw [map_one,rim_one]
      map_mul' x y := by rw [map_mul,x.rim_mul] }

lemma rimHom_val (x : s.Edge (0:R)) : (s.rimHom x).val = s.rim (Edge.src x) := rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Step
