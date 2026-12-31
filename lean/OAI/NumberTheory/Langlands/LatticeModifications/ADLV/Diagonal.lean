module

public import OAI.NumberTheory.Langlands.LatticeModifications.ADLV.Reach
public import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Diagonal galleries and rotations
-/

@[expose] public section

noncomputable section

/-! ## Diagonal frames -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.ADLV

open _root_.OAI.NumberTheory.Langlands.Witt AG
variable {n p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]

def tor (u : Fin n → (Laurent p R)ˣ) : GroupMat n p R where
  val := Matrix.diagonal fun i => (u i).val
  inv := Matrix.diagonal fun i => ((u i)⁻¹).val
  val_inv := by simp [Matrix.diagonal_mul_diagonal]
  inv_val := by simp [Matrix.diagonal_mul_diagonal]

lemma tor_val (u : Fin n → (Laurent p R)ˣ) :
    (tor u).val = Matrix.diagonal (fun i => (u i).val) := rfl

lemma tor_inv (u : Fin n → (Laurent p R)ˣ) : (tor u)⁻¹ = tor u⁻¹ := rfl

abbrev Vec (n : ℕ) := Fin n → ℤ

def diag (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (a : Vec n) : GroupMat n p R :=
  tor (fun i => Laurent.pu p R ^ a i)

lemma diag_val (a : Vec n) :
    (diag p R a).val = Matrix.diagonal (fun i => Laurent.pz p R (a i)) := rfl

@[simp]
lemma diag_zero : diag p R (0 : Vec n) = 1 := Units.ext (by simp [diag_val])

lemma diag_add (a b : Vec n) : diag p R (a+b) = diag p R a * diag p R b :=
  Units.ext (by simp only [diag_val, Pi.add_apply, Laurent.pz_add,
    Units.val_mul, Matrix.diagonal_mul_diagonal])

lemma diag_neg (a : Vec n) : diag p R (-a) = (diag p R a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← diag_add, neg_add_cancel, diag_zero])

lemma diag_diff (a b : Vec n) : (diag p R a)⁻¹ * diag p R b = diag p R (b-a) := by
  rw [← diag_neg, ← diag_add, neg_add_eq_sub]

@[simp]
lemma map_diag (f : Laurent p R →+* Laurent p S) (a : Vec n) :
    gmap f (diag p R a) = diag p S a := by
  apply Units.ext
  ext i j
  by_cases i=j <;> simp [gmap_apply, diag_val, *, Laurent.hom_pz]

variable [PerfectRing R p] [ZeroCast R p]

lemma size_diagonal {d : Fin n → Laurent p R} {m : ℤ} :
    Size m (Matrix.diagonal d) ↔ ∀ i, (d i).Fil (-m) := by
  constructor
  · exact fun h i => by simpa using h i i
  intro h i j
  by_cases i=j <;> simp [*]

variable [IsDomain R]

lemma fil_pz {a b : ℤ} : (Laurent.pz p R b).Fil a ↔ a ≤ b := by
  rw [← Laurent.le_ord_iff, Laurent.ord_pz, WithTop.coe_le_coe]

lemma size_diag {a : Vec n} {m : ℤ} :
    Size m (diag p R a).val ↔ ∀ i, -m ≤ a i := by
  simp only [diag_val, size_diagonal, fil_pz]

lemma bound_diag {a : Vec n} {m : ℤ} :
    Bound m (diag p R a) ↔ ∀ i, |a i| ≤ m := by
  simp [Bound, ← diag_neg, size_diag, abs_le, forall_and]

def total (a : Vec n) := ∑ i, a i

def mass (a : Vec n) := ∑ i, |a i|

lemma abs_le_mass (a : Vec n) (i) : |a i| ≤ mass a :=
  Finset.single_le_sum (f := fun i => |a i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

lemma abs_total_le (a : Vec n) : |total a| ≤ mass a :=
  Finset.abs_sum_le_sum_abs _ _

lemma degree_diag (a : Vec n) : degree (diag p R a) = total a := by
  apply WithTop.coe_injective
  have h (s : Finset (Fin n)) :
      Laurent.pz p R (∑ i ∈ s, a i) = ∏ i ∈ s, Laurent.pz p R (a i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert _ _ h ih => rw [Finset.sum_insert h, Laurent.pz_add, ih, Finset.prod_insert h]
  rw [← ord_det, diag_val, Matrix.det_diagonal, ← h, Laurent.ord_pz]; rfl

structure Advance (w : ℤ) (a b : Vec n) : Prop where
  forward : 0 ≤ w → a ≤ b
  backward : w ≤ 0 → b ≤ a
  diff : total b - total a = w

lemma step_diag {a b : Vec n} {w : ℤ} :
    Step w (diag p R a) (diag p R b) ↔ Advance w a b := by
  have k (x y : Vec n) : Size 0 ((diag p R x)⁻¹ * diag p R y).val ↔ x ≤ y := by
    simp [diag_diff, size_diag, Pi.le_def]
  constructor
  · rintro ⟨f, r, d⟩
    simp only [k, degree_diag] at f r d
    exact ⟨f, r, d⟩
  · rintro ⟨f, r, d⟩
    constructor <;> simp only [k, degree_diag] <;> assumption

variable {V : Type} {D : Diagram V}

def chain (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (A : V → Vec n) :
    Frames n p V R := fun v => diag p R (A v)

structure Light (D : Diagram V) (m : ℤ) (A : V → Vec n) : Prop where
  step (v) : Advance (D.weight v) (A v) (A (D.s v))
  bound (v) : mass (A v) ≤ m

variable {A : V → Vec n} {m : ℤ}

lemma Good.advance (h : Good D m (chain p R A)) (v) :
    Advance (D.weight v) (A v) (A (D.s v)) := by simpa [chain, step_diag] using h.step v

lemma Light.good (h : Light D m A) : Good D m (chain p R A) where
  bound v := bound_diag.mpr fun i => (abs_le_mass _ i).trans (h.bound v)
  step v := by simpa [chain, step_diag] using h.step v

end OAI.NumberTheory.Langlands.LatticeModifications.ADLV

/-! ## Rotating two coordinates -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.ADLV

open _root_.OAI.NumberTheory.Langlands.Witt AG

variable {n p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]
variable {i j : Fin n}

def shear (h : i ≠ j) (x : Laurent p R) : GroupMat n p R where
  val := Matrix.transvection i j x
  inv := Matrix.transvection i j (-x)
  val_inv := by rw [Matrix.transvection_mul_transvection_same (h := h)]; simp
  inv_val := by rw [Matrix.transvection_mul_transvection_same (h := h)]; simp

variable (h : i ≠ j)

lemma shear_val (x : Laurent p R) : (shear h x).val = Matrix.transvection i j x := rfl

@[simp] lemma shear_zero : shear h (0 : Laurent p R) = 1 := Units.ext (by simp [shear_val])

lemma map_shear (f : Laurent p R →+* Laurent p S) (x : Laurent p R) :
    gmap f (shear h x) = shear h (f x) := by
  apply Units.ext
  rw [gmap_val, shear_val, shear_val]
  unfold Matrix.transvection
  rw [map_add, map_one]
  congr 1
  ext a b
  by_cases i=a ∧ j=b <;> simp [Matrix.single, *]

lemma commute_shear (x : Laurent p R) {a : Vec n} (ha : a i = a j) :
    Commute (shear h x) (diag p R a) := by
  apply Units.ext
  simp only [Units.val_mul, shear_val, diag_val, Matrix.transvection, add_mul, mul_add,
    one_mul, mul_one]
  congr 1
  ext r c
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : i=r ∧ j=c
  · obtain ⟨rfl, rfl⟩ := h
    rw [ha, mul_comm]
  · simp [Matrix.single, h]

def spin (h : i ≠ j) (x : Laurent p R) : GroupMat n p R :=
  shear h x * shear h.symm (-x) * shear h x

@[simp] lemma spin_zero : spin h (0 : Laurent p R) = 1 := by simp [spin]

lemma map_spin (f : Laurent p R →+* Laurent p S) (x : Laurent p R) :
    gmap f (spin h x) = spin h (f x) := by simp [spin, map_shear]

lemma commute_spin (x : Laurent p R) {a : Vec n} (ha : a i = a j) :
    Commute (spin h x) (diag p R a) :=
  ((commute_shear h _ ha).mul_left (commute_shear h.symm _ ha.symm)).mul_left
    (commute_shear h _ ha)

lemma spin_columns (M : Mat n p R) (r c) :
    (M * (spin h (1 : Laurent p R)).val) r c =
    if c = i then -M r j else if c = j then M r i else M r c := by
  simp only [spin, Units.val_mul, shear_val, ← mul_assoc]
  by_cases c=i
  · subst c; simp [h]
  by_cases c=j
  · subst c; simp [h, h.symm]
  simp [*]

lemma spin_diag (a : Vec n) :
    spin h 1 * diag p R a = diag p R (a ∘ Equiv.swap i j) * spin h 1 := by
  apply Units.ext
  simp only [Units.val_mul, diag_val]
  ext r c
  rw [Matrix.mul_diagonal, spin_columns]
  have e := spin_columns h (1 : Mat n p R) r c
  rw [one_mul] at e
  rw [e]
  by_cases c=i
  · subst c; simp [Matrix.one_apply, Matrix.diagonal_apply]; split <;> simp_all
  by_cases c=j
  · subst c; simp [h.symm, Matrix.one_apply, Matrix.diagonal_apply]; split <;> simp_all
  simp [*, Matrix.one_apply, Matrix.diagonal_apply]
  split <;> simp_all [Equiv.swap_apply_def]

def basis (i : Fin n) (k : ℤ) : Vec n := fun j => if j = i then k else 0

/-- Rotation centered at a wall where the coordinate difference equals `k`. -/
def rotation (h : i ≠ j) (k : ℤ) (x : Laurent p R) : GroupMat n p R :=
  diag p R (basis i k) * spin h x * (diag p R (basis i k))⁻¹

@[simp] lemma rotation_zero (k : ℤ) : rotation h k (0 : Laurent p R) = 1 := by
  simp [rotation]

lemma map_rotation (k : ℤ) (f : Laurent p R →+* Laurent p S) (x : Laurent p R) :
    gmap f (rotation h k x) = rotation h k (f x) := by simp [rotation, map_spin]

def lower (i j : Fin n) (a : Vec n) := a - basis i 1 + basis j 1

lemma rotate_diag {k : ℤ} {a : Vec n} (ha : a i - a j = k+1) :
    rotation h k 1 * diag p R a = diag p R (lower i j a) * spin h 1 := by
  rw [rotation, mul_assoc, diag_diff, mul_assoc, spin_diag, ← mul_assoc, ← diag_add]
  have e : basis i k + (a - basis i k) ∘ Equiv.swap i j = lower i j a := by
    funext c
    by_cases c=i
    · subst c; simp [basis, lower, h, h.symm]; omega
    by_cases c=j
    · subst c; simp [basis, lower, h.symm]; omega
    simp [Equiv.swap_apply_def, *, basis, lower]
  rw [e]

lemma rotate_fix {k : ℤ} (x : Laurent p R) {a : Vec n} (ha : a i - a j = k) :
    rotation h k x * diag p R a = diag p R a * spin h x := by
  have e : (a - basis i k) i = (a - basis i k) j := by
    simp [basis, h.symm]
    omega
  rw [rotation, mul_assoc, diag_diff, mul_assoc, (commute_spin h x e).eq,
    ← mul_assoc, ← diag_add, add_sub_cancel]

variable [PerfectRing R p] [ZeroCast R p]

lemma bound_shear {x : Laurent p R} (hx : x.Fil 0) : Bound 0 (shear h x) := by
  have t {y : Laurent p R} (hy : y.Fil 0) : Size 0 (Matrix.transvection i j y) := by
    apply Size.one.add
    intro r c
    by_cases i=r ∧ j=c <;> simp [Matrix.single, *]
  exact ⟨t hx, t hx.neg⟩

lemma bound_spin {x : Laurent p R} (hx : x.Fil 0) : Bound 0 (spin h x) :=
  ((bound_shear h hx).mul (bound_shear h.symm hx.neg)).mul (bound_shear h hx)

lemma bound_rotation [IsDomain R] (k : ℤ) {x : Laurent p R} (hx : x.Fil 0) :
    Bound (2 * |k|) (rotation h k x) := by
  have d : Bound |k| (diag p R (basis i k)) := by
    apply bound_diag.mpr
    intro c
    by_cases c=i <;> simp [basis, *, abs_nonneg]
  exact ((d.mul (bound_spin h hx)).mul d.inv).mono (by omega)

end OAI.NumberTheory.Langlands.LatticeModifications.ADLV
