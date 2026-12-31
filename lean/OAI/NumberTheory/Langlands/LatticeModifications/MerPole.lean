module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsGauge
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Normed.Ring.Ultra
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Meromorphic pole bounds

In natural log units.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {n : ℕ} {E R : Type} [NormedCommRing R]

namespace MatFamily

/-- Entrywise norm bound. -/
def Pole (x : MatFamily n E R) (b : ℝ) := ∀ e i j, ‖x e i j‖ ≤ Real.exp b

namespace Pole

variable {x y : MatFamily n E R} {b c : ℝ}

lemma mono (h : x.Pole b) (le : b ≤ c) : x.Pole c :=
  fun e i j => (h e i j).trans (Real.exp_le_exp.mpr le)

lemma zero : Pole (0 : MatFamily n E R) b := by
  intro e i j
  simpa using (Real.exp_pos b).le

lemma one [NormOneClass R] : Pole (1 : MatFamily n E R) 0 := by
  intro e i j
  rw [Real.exp_zero, Pi.one_apply, Matrix.one_apply]
  split <;> simp

lemma neg (h : x.Pole b) : Pole (-x) b := by intro e i j; simpa using h e i j

variable [IsUltrametricDist R]

lemma add (hx : x.Pole b) (hy : y.Pole b) : Pole (x+y) b :=
  fun _ _ _ => (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hx ..) (hy ..))

lemma sub (hx : x.Pole b) (hy : y.Pole b) : Pole (x-y) b := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma trans {z : MatFamily n E R} (h : Pole (x-y) b) (k : Pole (y-z) b) :
    Pole (x-z) b := by simpa using h.add k

lemma mul (hx : x.Pole b) (hy : y.Pole c) : Pole (x*y) (b+c) := by
  intro e i j
  rw [Pi.mul_apply, Matrix.mul_apply]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_pos _).le
  intro k _
  rw [Real.exp_add]
  exact (norm_mul_le ..).trans
    (mul_le_mul (hx ..) (hy ..) (norm_nonneg _) (Real.exp_pos _).le)

end Pole
end MatFamily

namespace Gauge

/-- Pole bound for a gauge and its inverse. -/
def Pole (x : Gauge n E R) (b : ℝ) : Prop :=
  (matrix x).Pole b ∧ (matrix x⁻¹).Pole b

/-- Agreement through a depth. -/
def Agrees (x y : Gauge n E R) (d : ℝ) : Prop :=
  MatFamily.Pole (matrix x - matrix y) (-d) ∧
    MatFamily.Pole (matrix x⁻¹ - matrix y⁻¹) (-d)

/-- Determinant is a unit in the ring of integers. -/
def Balanced (x : Gauge n E R) : Prop :=
  (∀ e, ‖(matrix x e).det‖ ≤ 1) ∧ (∀ e, ‖(matrix x⁻¹ e).det‖ ≤ 1)

variable {x y z : Gauge n E R} {b c : ℝ}

namespace Pole

lemma mono (h : x.Pole b) (le : b ≤ c) : x.Pole c :=
  ⟨h.1.mono le, h.2.mono le⟩

lemma one [NormOneClass R] : Pole (1 : Gauge n E R) 0 := by
  simp [Pole, MatFamily.Pole.one]

lemma inv (h : x.Pole b) : Pole x⁻¹ b := ⟨h.2, by rw [inv_inv]; exact h.1⟩

lemma mul [IsUltrametricDist R] (hx : x.Pole b) (hy : y.Pole c) :
    Pole (x*y) (b+c) := by
  rw [Pole, mul_inv_rev, map_mul, map_mul]
  exact ⟨hx.1.mul hy.1, (hy.2.mul hx.2).mono (add_comm ..).le⟩

end Pole

namespace Agrees

lemma refl (x : Gauge n E R) (d : ℝ) : x.Agrees x d := by
  simp [Agrees, MatFamily.Pole.zero]

lemma symm (h : x.Agrees y b) : y.Agrees x b :=
  ⟨by simpa using h.1.neg, by simpa using h.2.neg⟩

lemma trans [IsUltrametricDist R] (h : x.Agrees y b) (k : y.Agrees z b) :
    x.Agrees z b := ⟨h.1.trans k.1, h.2.trans k.2⟩

lemma mono (h : x.Agrees y b) (le : c ≤ b) : x.Agrees y c :=
  ⟨h.1.mono (neg_le_neg le), h.2.mono (neg_le_neg le)⟩

lemma inv (h : x.Agrees y b) : Agrees x⁻¹ y⁻¹ b :=
  ⟨h.2, by simpa using h.1⟩

end Agrees

namespace Balanced

lemma one [NormOneClass R] : Balanced (1 : Gauge n E R) := by simp [Balanced]

lemma inv (h : x.Balanced) : Balanced x⁻¹ := ⟨h.2, by simpa using h.1⟩

lemma mul (hx : x.Balanced) (hy : y.Balanced) : Balanced (x*y) := by
  rw [Balanced, mul_inv_rev, map_mul, map_mul]
  constructor
  · intro e
    rw [Pi.mul_apply, Matrix.det_mul]
    exact (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) (hx.1 e)).trans (hy.1 e))
  · intro e
    rw [Pi.mul_apply, Matrix.det_mul]
    exact (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) (hy.2 e)).trans (hx.2 e))

end Balanced

variable {S : Type} [NormedCommRing S] (f : R →+* S)

lemma Pole.map (hf : ∀ x, ‖f x‖ ≤ ‖x‖) (h : x.Pole b) :
    Pole (map f x) b :=
  ⟨fun _ _ _ => (hf _).trans (h.1 ..),
    by rw [← map_inv]; exact fun _ _ _ => (hf _).trans (h.2 ..)⟩

lemma Agrees.map (hf : ∀ x, ‖f x‖ ≤ ‖x‖) (h : x.Agrees y b) :
    Agrees (map f x) (map f y) b := by
  rw [Agrees, ← map_inv, ← map_inv]
  simp only [matrix_map, ← map_sub]
  exact ⟨fun _ _ _ => (hf _).trans (h.1 ..), fun _ _ _ => (hf _).trans (h.2 ..)⟩

lemma balanced_map_of_range_le {T : Type} [CommRing T] (f : T →+* S)
    (hf : ∀ x, ‖f x‖ ≤ 1) (x : Gauge n E T) :
    Balanced (map f x) := by
  simp only [Balanced, ← map_inv, matrix_map, MatFamily.map_apply, ← RingHom.map_det]
  exact ⟨fun _ => hf _, fun _ => hf _⟩

lemma Balanced.map (hf : ∀ x, ‖f x‖ ≤ ‖x‖) (h : x.Balanced) :
    Balanced (map f x) := by
  simp only [Balanced, ← map_inv, matrix_map, MatFamily.map_apply, ← RingHom.map_det]
  exact ⟨fun _ => (hf _).trans (h.1 _), fun _ => (hf _).trans (h.2 _)⟩

variable [NormOneClass R] [IsUltrametricDist R]

lemma norm_det_le {ι : Type*} [DecidableEq ι] [Fintype ι] (a : Matrix ι ι R)
    (ha : ∀ i j, ‖a i j‖ ≤ Real.exp b) : ‖a.det‖ ≤ Real.exp (Fintype.card ι * b) := by
  rw [Matrix.det_apply]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_pos _).le
  intro σ _
  have hm : ‖∏ i, a (σ i) i‖ ≤ ∏ _i : ι, Real.exp b :=
    (Finset.norm_prod_le ..).trans
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => ha _ _))
  rw [Real.exp_nat_mul]
  simpa using hm

lemma Pole.zero_balanced (h : x.Pole 0) : x.Balanced :=
  ⟨fun e => by simpa using norm_det_le _ (h.1 e),
    fun e => by simpa using norm_det_le _ (h.2 e)⟩

end Gauge
end OAI.NumberTheory.Langlands.LatticeModifications
