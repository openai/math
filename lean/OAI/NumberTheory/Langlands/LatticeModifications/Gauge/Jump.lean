module

public import OAI.NumberTheory.Langlands.LatticeModifications.GaugeFil
public import Mathlib.RingTheory.WittVector.Teichmuller
import OAI.NumberTheory.Langlands.WittVector.Unit
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Modifying a frame upwards along one residue line

`jump p e j B` is a Teichmüller matrix change followed by dilation
of column `j` on wire `e` by `p⁻¹`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gauge

open AG _root_.OAI.NumberTheory.Langlands.Witt

variable (p : ℕ) [Fact p.Prime]
variable {n : ℕ} {E A B : Type} [CommRing A] [CommRing B]

def teichLift [ZeroCast A p] (x : Gauge n E A) : Gauge n E (WittVector p A) :=
  fun e => IsUnit.unit (a := (matrix x e).map (WittVector.teichmuller p)) (by
    rw [Matrix.isUnit_iff_isUnit_det, WittVector.isUnit_iff_coeff_zero]
    change IsUnit (WittVector.constantCoeff _)
    rw [RingHom.map_det, ← Matrix.isUnit_iff_isUnit_det]
    convert (x e).isUnit using 1
    ext i j
    change (WittVector.teichmuller p ((x e).val i j)).coeff 0 = _
    simp)

lemma red_teichLift [ZeroCast A p] (x : Gauge n E A) :
    map WittVector.constantCoeff (teichLift p x) = x := by
  ext e i j
  change (WittVector.teichmuller p ((x e).val i j)).coeff 0 = _
  simp

lemma map_teichLift [ZeroCast A p] [ZeroCast B p] (x : Gauge n E A) (φ : A →+* B) :
    map (WittVector.map φ) (teichLift p x) = teichLift p (map φ x) := by
  funext e
  apply Units.ext
  apply Matrix.ext
  intro i j
  change WittVector.map φ (WittVector.teichmuller p ((x e).val i j)) = _
  rw [WittVector.map_teichmuller]
  rfl

variable (A) in
def bias (v : E → Fin n → ℤ) : Gauge n E (Laurent p A) :=
  fun e => {
    val := Matrix.diagonal (fun i => Laurent.pz p A (v e i))
    inv := Matrix.diagonal (fun i => Laurent.pz p A (- v e i))
    val_inv := by rw [Matrix.diagonal_mul_diagonal]; simp [← Laurent.pz_add]
    inv_val := by rw [Matrix.diagonal_mul_diagonal]; simp [← Laurent.pz_add] }

variable (v : E → Fin n → ℤ)

lemma inv_bias : (bias p A v)⁻¹ = bias p A (-v) :=
  matrix_injective rfl

lemma matrix_bias (e : E) : matrix (bias p A v) e =
    Matrix.diagonal (fun i => Laurent.pz p A (v e i)) := rfl

lemma map_bias (φ : Laurent p A →+* Laurent p B) :
    map φ (bias p A v) = bias p B v := by
  apply matrix_injective
  rw [matrix_map]
  funext e
  rw [MatFamily.map_apply, matrix_bias, matrix_bias]
  ext i j
  by_cases h : i = j
  · subst j; simp [Laurent.hom_pz]
  · simp [h]

lemma bias_conj (x : Gauge n E (Laurent p A)) (e : E) (i j : Fin n) :
    matrix ((bias p A v)⁻¹ * x * bias p A v) e i j =
    Laurent.pz p A (v e j - v e i) * matrix x e i j := by
  rw [map_mul, map_mul, Pi.mul_apply, Pi.mul_apply, inv_bias, matrix_bias,
    matrix_bias, Matrix.mul_diagonal, Matrix.diagonal_mul, sub_eq_add_neg, Laurent.pz_add]
  rw [mul_comm, ← mul_assoc]
  rfl

variable [ZeroCast A p]

lemma fil_bias [PerfectRing A p] {d : ℤ} (h : ∀ e i, d ≤ v e i) :
    (matrix (bias p A v)).Fil d := by
  intro e i j
  rw [matrix_bias]
  by_cases he : i = j
  · subst j; rw [Matrix.diagonal_apply_eq]; exact (Laurent.pz_fil _).weaken (h e i)
  · rw [Matrix.diagonal_apply_ne _ he]; exact Laurent.zero_fil _

open Classical in
/-- Single expanding coordinate. -/
def bump (e : E) (j : Fin n) : E → Fin n → ℤ :=
  fun e' i => if e' = e ∧ i = j then -1 else 0

variable (e : E) (j : Fin n)

def jump (x : Gauge n E A) : Gauge n E (Laurent p A) :=
  laurent (teichLift p x) * bias p A (bump e j)

lemma bounded_jump [PerfectRing A p] (x : Gauge n E A) :
    (jump p e j x).Bounded 1 := by
  unfold jump
  apply Bounded.mul (b := 1) (bounded_laurent _)
  constructor
  · exact fil_bias _ _ fun _ _ => by unfold bump; split <;> decide
  · rw [inv_bias]
    apply fil_bias
    intro e i
    rw [Pi.neg_apply, Pi.neg_apply]
    unfold bump; split <;> decide

lemma map_jump [ZeroCast B p] (φ : A →+* B) (x : Gauge n E A) :
    map (Laurent.map φ) (jump p e j x) = jump p e j (map φ x) := by
  rw [jump, map_mul, map_bias, ← laurent_map, map_teichLift]; rfl

/-- Column condition prior to bias. -/
def pegColumn (u : Gauge n E (WittVector p A)) (c : A) : Prop :=
  ∀ i, (matrix u e i j).coeff 0 = if i = j then c else 0

lemma pegColumn_teich (u : Gauge n E (WittVector p A))
    (x y : Gauge n E A) (c : A)
    (hc : ∀ i, matrix (map WittVector.constantCoeff u * x) e i j =
      matrix y e i j * c) :
    pegColumn p e j ((teichLift p y)⁻¹ * u * teichLift p x) c := by
  intro i
  change matrix (map WittVector.constantCoeff ((teichLift p y)⁻¹ * u * teichLift p x)) e i j = _
  rw [mul_assoc, map_mul, map_mul _ u, red_teichLift, map_inv, red_teichLift]
  conv_lhs => rw [map_mul, Pi.mul_apply, Matrix.mul_apply]
  simp only [hc, ← mul_assoc, ← Finset.sum_mul]
  rw [← Matrix.mul_apply, ← Pi.mul_apply, matrix_inv_mul_matrix, Pi.one_apply,
    Matrix.one_apply]
  split <;> simp

variable [PerfectRing A p]

lemma pegColumn_integral {u : Gauge n E (WittVector p A)}
    {c : A} (h : pegColumn p e j u c) :
    (matrix ((bias p A (bump e j))⁻¹ * laurent u * bias p A (bump e j))).Fil 0 := by
  intro a r s
  rw [bias_conj, Laurent.fil_pz_mul]
  change (Laurent.of (matrix u a r s)).Fil _
  rw [Laurent.fil_of_iff]
  intro i hi
  unfold bump at hi
  split at hi
  case isFalse => split at hi <;> omega
  rename_i he
  obtain ⟨rfl, rfl⟩ := he
  split at hi
  case isTrue => omega
  rename_i hn
  obtain rfl : i = 0 := by omega
  rw [h, ite_eq_right (fun e => hn ⟨rfl, e⟩)]

lemma pegColumn_row {u w : Gauge n E (WittVector p A)} {c : A}
    (h : pegColumn p e j u c)
    (hw : laurent w = (bias p A (bump e j))⁻¹ * laurent u * bias p A (bump e j))
    (i) :
    (matrix w e j i).coeff 0 = if i = j then c else 0 := by
  have hm := bias_conj p (bump e j) (laurent u) e j i
  rw [← hw] at hm
  change Laurent.of (matrix w e j i) = _ * Laurent.of (matrix u e j i) at hm
  split
  · subst i
    rw [sub_self, Laurent.pz_zero, one_mul] at hm
    rw [Laurent.of_injective hm, h, ite_eq_left rfl]
  · rename_i he
    have : (Laurent.of (matrix w e j i)).Fil 1 := by
      rw [hm, Laurent.fil_pz_mul]
      unfold bump
      rw [ite_eq_right (fun e => he e.2), ite_eq_left ⟨rfl, rfl⟩]
      exact Laurent.fil_of _
    exact (Laurent.fil_of_iff _).mp this 0 (by decide)

end OAI.NumberTheory.Langlands.LatticeModifications.Gauge
