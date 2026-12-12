module

public import OAI.NumberTheory.Transcendence.Torsion.ZHat
public import Mathlib.Data.Matrix.Mul

/-!
# Profinite scalar multiplication of torsion labels

This file provides
* `ZHat.torsionModule` for torsion groups; global instance only on `QZ`.
  On torsion killed by `m`, the action is via reduction mod `m`.
* `QZ.ofZMod m`: mapping finite-level labels into Q/Z, by division by `m`.
* `mv`: a heterogeneous and rectangular counterpart of `Matrix.mulVec`
  (for square matrices, Mathlib.LinearAlgebra.Matrix.Module has the same
  operation as a scoped instance of scalar multiplication).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Function

namespace ZHat

variable {M : Type*} [AddCommGroup M]
variable (t : ∀ x : M, IsOfFinAddOrder x)

def torsionSMul (t : ∀ x : M, IsOfFinAddOrder x) (a : ZHat) (x : M) : M :=
  have : NeZero (addOrderOf x) := ⟨(t x).addOrderOf_pos.ne'⟩
  (mod (addOrderOf x) a).val • x

lemma torsionSMul_eq {m n : ℕ} [NeZero m] {a : ZHat} {x : M}
    (hx : m • x = 0) (ha : mod m a = n) :
    torsionSMul t a x = n • x := by
  have : NeZero (addOrderOf x) := ⟨(t x).addOrderOf_pos.ne'⟩
  have : addOrderOf x ∣ m := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx
  unfold torsionSMul
  rw [nsmul_eq_nsmul_iff_modEq, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val,
    ← cast_mod this, ha]
  exact ZMod.cast_natCast this n

lemma common_level {ι : Type*} [Finite ι] {x : ι → M}
    (h : ∀ i, IsOfFinAddOrder (x i)) : ∃ m : ℕ+, ∀ i, m.val • x i = 0 := by
  classical
  let := Fintype.ofFinite ι
  refine ⟨⟨∏ i, addOrderOf (x i), Finset.prod_pos (fun i _ => (h i).addOrderOf_pos)⟩, ?_⟩
  intro i
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

lemma torsionSMul_val {m : ℕ} [NeZero m] (a : ZHat) {x : M}
    (hx : m • x = 0) : torsionSMul t a x = (mod m a).val • x :=
  torsionSMul_eq t hx (by simp)

/-- The canonical profinite scalar action on a torsion group. -/
@[implicit_reducible]
def torsionModule (t : ∀ x : M, IsOfFinAddOrder x) : Module ZHat M where
  smul := torsionSMul t
  one_smul x := by
    have : NeZero (addOrderOf x) := ⟨(t x).addOrderOf_pos.ne'⟩
    exact (torsionSMul_eq t (n := 1) (addOrderOf_nsmul_eq_zero x) (by simp)).trans (one_smul ..)
  mul_smul a b x := by
    have : NeZero (addOrderOf x) := ⟨(t x).addOrderOf_pos.ne'⟩
    have hx := addOrderOf_nsmul_eq_zero x
    change torsionSMul t (a*b) x = torsionSMul t a (torsionSMul t b x)
    rw [torsionSMul_val t b hx, torsionSMul_val t a (m := addOrderOf x), ← mul_smul]
    · exact torsionSMul_eq t hx (by simp)
    · rw [smul_comm, hx, smul_zero]
  add_smul a b x := by
    have : NeZero (addOrderOf x) := ⟨(t x).addOrderOf_pos.ne'⟩
    have hx := addOrderOf_nsmul_eq_zero x
    change torsionSMul t (a+b) x = torsionSMul t a x + torsionSMul t b x
    rw [torsionSMul_val t a hx, torsionSMul_val t b hx, ← add_smul]
    exact torsionSMul_eq t hx (by simp)
  smul_zero a := by change torsionSMul t a 0 = 0; simp [torsionSMul]
  zero_smul x := by change torsionSMul t 0 x = 0; simp [torsionSMul]
  smul_add a x y := by
    let z : Bool → M | true => x | false => y
    obtain ⟨m, hm⟩ := common_level (x := z) (fun i => t _)
    have hx : m.val • x = 0 := hm true
    have hy : m.val • y = 0 := hm false
    have hxy : m.val • (x+y) = 0 := by rw [smul_add, hx, hy, add_zero]
    change torsionSMul t a (x+y) = torsionSMul t a x + torsionSMul t a y
    rw [torsionSMul_val t a hxy, torsionSMul_val t a hx, torsionSMul_val t a hy, smul_add]

lemma smul_eq_nsmul [Module ZHat M] {m : ℕ} [NeZero m]
    (a : ZHat) {x : M} (hx : m • x = 0) : a • x = (mod m a).val • x := by
  obtain ⟨c, hc⟩ := dvd_sub_mod_val m a
  rw [← Nat.cast_smul_eq_nsmul ZHat, ← sub_eq_zero, ← sub_smul, hc,
    mul_comm, mul_smul, Nat.cast_smul_eq_nsmul, hx, smul_zero]

lemma map_smul_of_torsion [Module ZHat M] {N : Type*} [AddCommGroup N] [Module ZHat N]
    (f : M →+ N) (a : ZHat) {x : M} (hx : IsOfFinAddOrder x) : f (a • x) = a • f x := by
  have : NeZero (addOrderOf x) := ⟨hx.addOrderOf_pos.ne'⟩
  rw [smul_eq_nsmul a (addOrderOf_nsmul_eq_zero x), map_nsmul, smul_eq_nsmul a
    (m := addOrderOf x) (by rw [← map_nsmul]; simp)]

end ZHat

namespace QZ

/-- Reduction mod `ℤ` -/
def mk : ℚ →+ QZ := QuotientAddGroup.mk' _

lemma mk_apply (x : ℚ) : mk x = (x : AddCircle (1:ℚ)) := rfl

lemma surjective_mk : Surjective mk := QuotientAddGroup.mk'_surjective _

lemma mk_eq_zero (x : ℚ) : mk x = 0 ↔ ∃ z : ℤ, (z:ℚ) = x := by
  simp [mk_apply, AddSubgroup.mem_zmultiples_iff]

@[simp] lemma mk_intCast (z : ℤ) : mk z = 0 := (mk_eq_zero _).mpr ⟨_, rfl⟩
@[simp] lemma mk_natCast (n : ℕ) : mk n = 0 := by simpa using mk_intCast n
@[simp] lemma mk_one : mk 1 = 0 := by simpa using mk_intCast 1

lemma torsion (x : QZ) : IsOfFinAddOrder x := by
  obtain ⟨a, rfl⟩ := surjective_mk x
  exact AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div.mpr ⟨a, by simp⟩

instance : Module ZHat QZ := ZHat.torsionModule torsion

section
variable (m : ℕ) [NeZero m]

/-- Include classes mod `m` in `QZ` by dividing the representative by `m`. -/
def ofZMod : ZMod m →+ QZ :=
  ZMod.lift _ ⟨AddMonoidHom.mk' (fun z => mk (z / m)) (by simp [add_div]),
    by simp [div_self (NeZero.ne _)]⟩

@[simp] lemma ofZMod_intCast (z : ℤ) : ofZMod m z = mk (z / m) := by simp [ofZMod]
@[simp] lemma ofZMod_natCast (n : ℕ) : ofZMod m n = mk (n / m) := by simpa using ofZMod_intCast m n

lemma ofZMod_apply (x : ZMod m) : ofZMod m x = mk (x.val / m) := by
  rw [← ofZMod_natCast, ZMod.natCast_zmod_val]

@[simp] lemma nsmul_ofZMod (x : ZMod m) : m • ofZMod m x = 0 := by
  rw [← map_nsmul]
  simp [nsmul_eq_mul]

lemma injective_ofZMod : Injective (ofZMod m) := by
  refine (injective_iff_map_eq_zero _).mpr (fun x hx => ?_)
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  rw [ofZMod_intCast, mk_eq_zero] at hx
  obtain ⟨w, hw⟩ := hx
  replace hw := (div_eq_iff (NeZero.ne _)).mp hw.symm
  have h : z = w * m := by exact_mod_cast hw
  simp [h]

@[simp] lemma ofZMod_inj (x y : ZMod m) : ofZMod m x = ofZMod m y ↔ x = y :=
  (injective_ofZMod m).eq_iff

@[simp] lemma ofZMod_eq_zero (x : ZMod m) : ofZMod m x = 0 ↔ x = 0 := by
  simpa using ofZMod_inj m x 0

lemma exists_ofZMod {x : QZ} (hx : m • x = 0) : ∃ y, ofZMod m y = x := by
  obtain ⟨k, _, rfl⟩ := (AddCircle.nsmul_eq_zero_iff (NeZero.pos m)).mp hx
  exact ⟨k, by rw [ofZMod_natCast, mul_one]; rfl⟩

lemma smul_ofZMod (a : ZHat) (x : ZMod m) :
    a • ofZMod m x = ofZMod m (ZHat.mod m a * x) := by
  rw [ZHat.smul_eq_nsmul a (nsmul_ofZMod m x), ← map_nsmul]
  simp [nsmul_eq_mul]

/-- Reduction of `x` modulo a divisor corresponds to multiplication in QZ. -/
lemma ofZMod_cast {n : ℕ} [NeZero n] (h : m ∣ n) (x : ZMod n) :
    ofZMod m x.cast = (n / m) • ofZMod n x := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  rw [ZMod.cast_intCast h, ofZMod_intCast, ofZMod_intCast, ← map_nsmul, nsmul_eq_mul,
    Nat.cast_div h (NeZero.ne _)]
  congr 1
  field_simp [show (n:ℚ) ≠ 0 from NeZero.ne _, show (m:ℚ) ≠ 0 from NeZero.ne _]

/-- Change of level in the direct system. -/
def toLevel (n : ℕ) (h : m ∣ n) : ZMod m →+ ZMod n :=
  ZMod.lift m ⟨AddMonoidHom.mk' (fun z => z * ((n / m : ℕ) : ZMod n)) (by simp [add_mul]), by
    simp [← Nat.cast_mul, Nat.mul_div_cancel' h]⟩

omit [NeZero m] in
@[simp] lemma toLevel_intCast {n : ℕ} (h : m ∣ n) (z : ℤ) :
    toLevel m n h z = z * (n / m : ℕ) := by
  simp [toLevel]

@[simp] lemma ofZMod_toLevel {n : ℕ} [NeZero n] (h : m ∣ n) (x : ZMod m) :
    ofZMod n (toLevel m n h x) = ofZMod m x := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  have hc := ofZMod_cast m h (z : ZMod n)
  rw [ZMod.cast_intCast h] at hc
  rw [toLevel_intCast, hc, ← map_nsmul, nsmul_eq_mul, mul_comm]

end

variable {ι : Type*}

lemma torsion_vec [Finite ι] (x : ι → QZ) : IsOfFinAddOrder x := by
  obtain ⟨m, hm⟩ := ZHat.common_level (fun i => torsion (x i))
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, m.pos, funext hm⟩

lemma exists_ofZMod_vec {m : ℕ} [NeZero m] {x : ι → QZ} (hx : m • x = 0) :
    ∃ y : ι → ZMod m, ofZMod m ∘ y = x := by
  choose y hy using fun i => exists_ofZMod m (x := x i) (congrFun hx i)
  exact ⟨y, funext hy⟩

@[simp] lemma nsmul_ofZMod_vec {m : ℕ} [NeZero m] (x : ι → ZMod m) :
    m • (ofZMod m ∘ x) = 0 := funext fun _ => nsmul_ofZMod _ _

end QZ

section Matrix
open scoped Matrix
variable {l m n M N R S : Type*} [Fintype n]

section
variable [Semiring R] [AddCommMonoid M] [Module R M]

/-- Rectangular matrix action on vectors valued in a module. -/
def mv (A : Matrix m n R) (x : n → M) : m → M :=
  fun i => ∑ j, A i j • x j

lemma mv_apply (A : Matrix m n R) (x : n → M) (i : m) :
    mv A x i = ∑ j, A i j • x j := rfl

lemma mv_eq_mulVec (A : Matrix m n R) (x : n → R) :
    mv A x = A *ᵥ x := rfl

@[simp] lemma one_mv [DecidableEq n] (x : n → M) :
    mv (1 : Matrix n n R) x = x := by
  ext i; simp [mv, Matrix.one_apply]

lemma mul_mv [Fintype m] (A : Matrix l m R) (B : Matrix m n R) (x : n → M) :
    mv (A * B) x = mv A (mv B x) := by
  ext i
  simp only [mv, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

@[simp] lemma zero_mv (x : n → M) : mv (0 : Matrix m n R) x = 0 := by
  ext; simp [mv]

@[simp] lemma mv_zero (A : Matrix m n R) : mv A (0 : n → M) = 0 := by
  ext; simp [mv]

lemma add_mv (A B : Matrix m n R) (x : n → M) :
    mv (A+B) x = mv A x + mv B x := by
  ext; simp [mv, add_smul, Finset.sum_add_distrib]

lemma mv_add (A : Matrix m n R) (x y : n → M) :
    mv A (x+y) = mv A x + mv A y := by
  ext; simp [mv, Finset.sum_add_distrib]

lemma smul_mv (a : R) (A : Matrix m n R) (x : n → M) :
    mv (a • A) x = a • mv A x := by
  ext; simp [mv, Finset.smul_sum, mul_smul]

lemma mv_smul [Monoid S] [DistribMulAction S M] [SMulCommClass R S M]
    (a : S) (A : Matrix m n R) (x : n → M) :
    mv A (a • x) = a • mv A x := by
  ext; simp [mv, Finset.smul_sum, smul_comm _ a]

/-- Additive version. -/
def mvAdd (A : Matrix m n R) : (n → M) →+ (m → M) where
  toFun := mv A
  map_zero' := mv_zero _
  map_add' := mv_add _

@[simp] lemma mvAdd_apply (A : Matrix m n R) (x : n → M) : mvAdd A x = mv A x := rfl

lemma mv_nsmul (A : Matrix m n R) (k : ℕ) (x : n → M) : mv A (k • x) = k • mv A x :=
  map_nsmul (mvAdd A) k x

lemma mv_diagonal [DecidableEq n] (d : n → R) (x : n → M) :
    mv (Matrix.diagonal d) x = fun i => d i • x i := by
  ext; simp [mv, Matrix.diagonal_apply]

variable [Semiring S] [AddCommMonoid N] [Module S N]

lemma map_mv (f : M →+ N) (g : R → S) (h : ∀ r x, f (r • x) = g r • f x)
    (A : Matrix m n R) (x : n → M) :
    f ∘ mv A x = mv (A.map g) (f ∘ x) := by
  ext; simp [mv, h]

lemma mv_map (A : Matrix m n R) (g : R → S)
    [Module S M] (h : ∀ r (x : M), g r • x = r • x) (x : n → M) :
    mv (A.map g) x = mv A x := by
  ext; simp [mv, h]

end

variable [Ring R] [AddCommGroup M] [Module R M]

lemma mv_neg (A : Matrix m n R) (x : n → M) :
    mv A (-x) = -mv A x := map_neg (mvAdd A) x

lemma mv_sub (A : Matrix m n R) (x y : n → M) :
    mv A (x-y) = mv A x - mv A y := map_sub (mvAdd A) x y

lemma mv_intCast (A : Matrix m n ℤ) (x : n → M) :
    mv (A.map (Int.castRingHom R)) x = mv A x :=
  mv_map A _ (by simp [Int.cast_smul_eq_zsmul]) x

lemma mv_intCast_map [AddCommGroup N] (f : M →+ N)
    (A : Matrix m n ℤ) (x : n → M) :
    f ∘ mv A x = mv A (f ∘ x) := by
  ext; simp [mv]

lemma mv_ofZMod {k : ℕ} [NeZero k] (A : Matrix m n ZHat) (x : n → ZMod k) :
    mv A (QZ.ofZMod k ∘ x) = QZ.ofZMod k ∘ (A.map (ZHat.mod k) *ᵥ x) := by
  ext; simp [mv, Matrix.mulVec, dotProduct, QZ.smul_ofZMod]

lemma mv_mk (A : Matrix m n ℤ) (x : n → ℚ) :
    mv A (QZ.mk ∘ x) = QZ.mk ∘ (A.map (Int.castRingHom ℚ) *ᵥ x) := by
  rw [← mv_eq_mulVec, mv_intCast, mv_intCast_map]

end Matrix

end OAI.NumberTheory.Transcendence
