module

public import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Slopes
public import OAI.NumberTheory.Langlands.LatticeModifications.Gauge.GaugeNear
public import OAI.NumberTheory.Langlands.Witt.Laurent.Order
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Arithmetic part of the orbit theorem: API -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Orbits
open AG _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : Type} {R : Type} [CommRing R]
variable [ZeroCast R p] [PerfectRing R p]
section
variable [IsDomain R]

private lemma det_nonzero (X : OneGL p R n) : X.val.det ≠ 0 :=
  (X.isUnit.map Matrix.detMonoidHom).ne_zero

def detOrd (X : OneGL p R n) : ℤ :=
  (Laurent.exists_ord_eq (det_nonzero X)).choose

lemma ord_det (X : OneGL p R n) : X.val.det.ord = ↑(detOrd X) :=
  (Laurent.exists_ord_eq (det_nonzero X)).choose_spec

lemma detOrd_mul (X Y : OneGL p R n) : detOrd (X * Y) = detOrd X + detOrd Y := by
  rw [← WithTop.coe_eq_coe, WithTop.coe_add, ← ord_det, ← ord_det, ← ord_det,
    Units.val_mul, Matrix.det_mul, Laurent.ord_mul]

@[simp] lemma detOrd_one : detOrd (1 : OneGL p R n) = 0 := by
  rw [← WithTop.coe_eq_coe, ← ord_det]
  simp

@[simp] lemma detOrd_inv (X : OneGL p R n) : detOrd X⁻¹ = -detOrd X := by
  rw [eq_neg_iff_add_eq_zero, ← detOrd_mul, inv_mul_cancel, detOrd_one]

@[simp] lemma detOrd_frob (X : OneGL p R n) : detOrd (frob X) = detOrd X := by
  rw [← WithTop.coe_eq_coe, ← ord_det, ← ord_det]
  change (Laurent.frob.toRingHom.mapMatrix X.val).det.ord = _
  rw [← RingHom.map_det]
  exact Laurent.ord_frob _

variable (p R) in
lemma detOrd_monomial (P : Weighted (Fin n)) :
    detOrd (P.monomialUnit (Laurent.pu p R)) = ∑ i, P.weight i := by
  let u := P.monomialUnit (Laurent.pu p R)
  have hd : u.val.submatrix id P.perm =
      Matrix.diagonal (fun i => Laurent.pz p R (P.weight i)) := by
    ext i j
    simp [u, Weighted.monomial_apply, Matrix.diagonal_apply, Laurent.pz]
  have hp (s : Finset (Fin n)) :
      ∏ i ∈ s, Laurent.pz p R (P.weight i) = Laurent.pz p R (∑ i ∈ s, P.weight i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [Finset.prod_insert hi, ih, Finset.sum_insert hi, Laurent.pz_add]
  have e := congrArg Laurent.ord (Matrix.det_permute' P.perm u.val)
  rw [hd, Matrix.det_diagonal, hp, Laurent.ord_pz] at e
  rw [← WithTop.coe_eq_coe, e, ← ord_det]
  rcases Int.units_eq_one_or P.perm.sign with h | h <;> simp [u,h]

end

open Gauge

/-- Change of basis. -/
@[expose] def ad (H : Gauge n E R) : MatFamily n E R ≃+ MatFamily n E R where
  toFun X := matrix H * X * matrix H⁻¹
  invFun X := matrix H⁻¹ * X * matrix H
  left_inv X := by
    dsimp only
    rw [mul_assoc,mul_assoc,matrix_inv_mul_matrix,mul_one,
        ← mul_assoc,matrix_inv_mul_matrix,one_mul]
  right_inv X := by
    dsimp only
    rw [mul_assoc,mul_assoc,matrix_mul_matrix_inv,mul_one,
        ← mul_assoc,matrix_mul_matrix_inv,one_mul]
  map_add' _ _ := by rw [mul_add,add_mul]

/-- Auxiliary lattices in the Lie algebra in basis H. -/
@[expose] def Region (H : Gauge n E (Laurent p R)) (d : Entries n E → ℤ) (z : ℤ)
    (X : MatFamily n E (Laurent p R)) : Prop :=
  ∀ a, (entries ((ad H).symm X) a).Fil (d a + z)

variable (σ : Equiv.Perm E)

/-- Lang map on Lie algebra. -/
@[expose] def L (C : Gauge n E (Laurent p R)) :
    MatFamily n E (Laurent p R) →+ MatFamily n E (Laurent p R) :=
  AddMonoidHom.id _ - T σ C C

/-- Matrix of the t-fold iterate. -/
@[expose] def iter (C : Gauge n E (Laurent p R)) : ℕ → Gauge n E (Laurent p R)
  | 0 => 1
  | t+1 => C * F σ (iter C t)

variable [Fintype E] {k : Type} [Field k] [CharP k p] [IsAlgClosed k]


/-- Classification & slope-convention assertions. -/
structure Classification (C : Gauge n E (Laurent p k)) : Prop where
  exists_slopes : ∃ q, HasSlopes σ C q
  unique {q q' : Slopes n E} : HasSlopes σ C q → HasSlopes σ C q' → ∀ e, Match (q e) (q' e)
  transport {q : Slopes n E} : HasSlopes σ C q → ∀ e, Match (q (σ e)) (q e)
  exists_circuit (e : E) : ∃ H P, Circuit σ C e H P ∧ P.Reduced
  circuit {q : Slopes n E} {e : E} {H : OneGL p k n} {P : Weighted (Fin n)} :
    HasSlopes σ C q → Circuit σ C e H P →
    Match (fun i => period σ e * q e i) P.slope
  balanced {q : Slopes n E} : HasSlopes σ C q →
    (Balanced q ↔ ∀ a : E → ℤ, (∀ e, a (σ e) = a e) → ∑ e, a e * detOrd (C e) = 0)
  le_gap {q : Slopes n E} : HasSlopes σ C q → Balanced q → q ≠ 0 → n ≤ gap q

/-- Estimates with constant D. -/
structure Estimates (C : Gauge n E (Laurent p k)) (D : ℤ) : Prop where
  precision {q : Slopes n E} (A : Gauge n E (Laurent p k)) (h : A.Near (4*D+1)) :
    HasSlopes σ C q → HasSlopes σ (A*C) q
  trivialize : Basic σ C → ∃ H, C * F σ H = H ∧ H.Bounded D
  basic : Basic σ C ↔ ∀ t, (iter σ C t).Bounded (2*D)
  finite_cover (z m : ℤ) : ∃ S : Set (MatFamily n E (Laurent p k)), S.Finite ∧
    ∀ X : MatFamily n E (Laurent p k), X.Fil z → (L σ C X).Fil (m + 6*D) →
      ∃ Y ∈ S, (X-Y).Fil m
  image {q : Slopes n E} : HasSlopes σ C q →
    ∃ (H : Gauge n E (Laurent p k)) (d t : Entries n E → ℤ),
      H.Bounded D ∧
      (∀ a, -D ≤ t a ∧ t a ≤ d a ∧ d a ≤ D) ∧
      (∑ a, ((d a : ℚ) - t a)) = gap q ∧
      ∀ z, L σ C '' {X | Region H d z X} = {X | Region H t z X}

variable (p n) in
/-- API.theorem. -/
structure Arithmetic : Prop where
  classification {k : Type} [Field k] [CharP k p] [IsAlgClosed k]
      (C : Gauge n E (Laurent p k)) : Classification σ C
  estimates (N : ℤ) :
    ∃ D : ℕ, ∀ (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
      (C : Gauge n E (Laurent p k)), C.Bounded N → Estimates σ C D
  sharp [Nonempty E] (k : Type) [Field k] [CharP k p] [IsAlgClosed k] (hn : 2 ≤ n) :
    ∃ (C : Gauge n E (Laurent p k)) (q : Slopes n E),
      HasSlopes σ C q ∧ Balanced q ∧ q ≠ 0 ∧ gap q = n

end OAI.NumberTheory.Langlands.LatticeModifications.Orbits
