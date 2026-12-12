module

public import OAI.NumberTheory.Transcendence.Torsion.ZHat
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
# Marking columns

Elementary API for the standard profinite columns used in marking formulas.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC
open Matrix Function

/-- Standard columns. -/
abbrev Col := Fin 2 → ZHat

namespace Col

def mod (m : ℕ) [NeZero m] : Col →+ Fin 2 → ZMod m where
  toFun x i := ZHat.mod m (x i)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

def proj (q : Nat.Primes) : Col →+ Fin 2 → ℤ_[q] where
  toFun x i := x i q
  map_zero' := rfl
  map_add' := by intros; rfl

def single (q : Nat.Primes) : (Fin 2 → ℤ_[q]) →+ Col where
  toFun x i := Pi.single q (x i)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [Pi.single_add]

def fromInt : (Fin 2 → ℤ) →+ Col where
  toFun x i := x i
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp
variable (q : Nat.Primes)

lemma proj_apply (x : Col) (i) : proj q x i = x i q := rfl

lemma single_apply (x : Fin 2 → ℤ_[q]) (i) :
    single q x i = Pi.single q (x i) := rfl

@[simp] lemma proj_single (x) : proj q (single q x) = x := by
  ext; simp [proj_apply, single_apply]

@[simp] lemma proj_single_ne {q p : Nat.Primes} (h : q ≠ p) (x) : proj q (single p x) = 0 := by
  ext; simp [proj_apply, single_apply,h]

lemma proj_ext {x y : Col} (h : ∀ q, proj q x = proj q y) : x = y := by
  funext i q
  exact congrFun (h q) i

lemma proj_mulVec (A : Matrix (Fin 2) (Fin 2) ZHat) (x : Col) :
    proj q (A *ᵥ x) = (A.map (ZHat.proj q)) *ᵥ (proj q x) :=
  funext ((ZHat.proj q).map_mulVec A x)

lemma mulVec_single (A : Matrix (Fin 2) (Fin 2) ZHat) (x) :
    A *ᵥ single q x = single q ((A.map (ZHat.proj q)) *ᵥ x) := by
  apply proj_ext
  intro p
  rw [proj_mulVec]
  by_cases h : p = q
  · subst p; simp
  · simp [h]

@[simp] lemma fromInt_apply (x) (i) : fromInt x i = x i := rfl

lemma fromInt_mulVec (A : Matrix (Fin 2) (Fin 2) ℤ) (x) :
    fromInt (A *ᵥ x) = A.map (Int.castRingHom ZHat) *ᵥ fromInt x :=
  funext ((Int.castRingHom ZHat).map_mulVec A x)

variable (m : ℕ) [NeZero m]

lemma mod_apply (x) (i) : mod m x i = ZHat.mod m (x i) := rfl

@[fun_prop] lemma continuous_mod : Continuous (mod m) :=
  continuous_pi (fun i => (ZHat.continuous_mod m).comp (continuous_apply i))

lemma mod_mulVec (A : Matrix (Fin 2) (Fin 2) ZHat) (x) :
    mod m (A *ᵥ x) = (A.map (ZHat.mod m)) *ᵥ mod m x :=
  funext ((ZHat.mod m).map_mulVec A x)

lemma mod_eq_zero (x) :
    mod m x = 0 ↔ ∃ y, x = m • y := by
  rw [funext_iff]
  simp only [mod_apply, Pi.zero_apply, ZHat.mod_eq_zero, dvd_def,
    ← nsmul_eq_mul, funext_iff, Pi.smul_apply, Classical.skolem]

lemma mod_eq (x y) :
    mod m x = mod m y ↔ ∃ z, x - y = m • z := by
  rw [← sub_eq_zero, ← map_sub, mod_eq_zero]

@[simp] lemma mod_fromInt (x) (i) : mod m (fromInt x) i = x i := by simp [mod_apply]

lemma mod_fromInt_surjective : Surjective ((mod m).comp fromInt) := by
  intro x
  exact ⟨fun i => (x i).val, by ext; simp⟩

lemma mod_surjective : Surjective (mod m) :=
  Surjective.of_comp (g := fromInt) (mod_fromInt_surjective m)

lemma mod_fromInt_eq_zero (x) : mod m (fromInt x) = 0 ↔ ∃ y, x = m • y := by
  simp only [funext_iff, Pi.smul_apply, Pi.zero_apply, mod_fromInt,
    ZMod.intCast_zmod_eq_zero_iff_dvd, dvd_def, ← nsmul_eq_mul, Classical.skolem]

lemma cast_mod {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) (x) (i) :
    (mod n x i).cast = mod m x i := ZHat.cast_mod h _

lemma mod_eq_of_dvd {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) {x y}
    (e : mod n x = mod n y) : mod m x = mod m y := by
  ext i
  rw [← cast_mod h, ← cast_mod h, e]

lemma mod_prime_pow (x) (i) (k : ℕ) :
    mod (q.val ^ k) x i = PadicInt.toZModPow k (proj q x i) :=
  ZHat.mod_prime_pow ..

end Col

variable {ι : Type*} [Fintype ι] {R S : Type*} [CommRing R] [CommRing S]

def colSpan (A : Matrix ι ι R) : AddSubgroup (ι → R) :=
  A.mulVecLin.range.toAddSubgroup

lemma mem_colSpan (A : Matrix ι ι R) (x) : x ∈ colSpan A ↔ ∃ y, A *ᵥ y = x := Iff.rfl

lemma index_colSpan_int (A : Matrix ι ι ℤ) [DecidableEq ι] (h : A.det ≠ 0) :
    (colSpan A).index = A.det.natAbs := by
  have hi : Injective A.mulVec := by
    intro x y he
    have e := congrArg (A.adjugate *ᵥ ·) he
    simpa only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, smul_right_inj h] using e
  rw [← LinearMap.det_toLin']
  exact (Submodule.natAbs_det_equiv _ (LinearEquiv.ofInjective A.mulVecLin hi)).symm

lemma index_colSpan_compatible
    {A : Matrix ι ι R} {B : Matrix ι ι S}
    (f : (ι → R) →+ (ι → S)) (hf : Surjective f)
    (g : (ι → R) → (ι → S)) (hg : Surjective g)
    (h : ∀ x, f (A *ᵥ x) = B *ᵥ g x) (hk : f.ker ≤ colSpan A) :
    (colSpan B).index = (colSpan A).index := by
  have e : (colSpan A).map f = colSpan B := by
    ext y
    simp only [AddSubgroup.mem_map, mem_colSpan]
    constructor
    · rintro ⟨_, ⟨x,rfl⟩,rfl⟩
      exact ⟨_, (h x).symm⟩
    · rintro ⟨z,rfl⟩
      obtain ⟨x,rfl⟩ := hg z
      exact ⟨_,⟨x,rfl⟩,h x⟩
  rw [← e, AddSubgroup.index_map, AddMonoidHom.range_eq_top.mpr hf,
    AddSubgroup.index_top, mul_one, sup_eq_left.mpr hk]

lemma smul_mem_colSpan [DecidableEq ι] {A : Matrix ι ι R} {d : R}
    (hd : A.det ∣ d) (x) : d • x ∈ colSpan A := by
  obtain ⟨c,rfl⟩ := hd
  exact ⟨A.adjugate *ᵥ (c • x), by
    simp [mulVec_mulVec, mul_adjugate, smul_mulVec, mul_smul]⟩

lemma index_colSpan_ZHat (A : Matrix (Fin 2) (Fin 2) ℤ) (h : A.det ≠ 0) :
    (colSpan (A.map (Int.castRingHom ZHat))).index = A.det.natAbs := by
  let n := A.det.natAbs
  let B := A.map (Int.castRingHom ZHat)
  have : NeZero n := ⟨Int.natAbs_ne_zero.mpr h⟩
  let C := B.map (ZHat.mod n)
  have hn : A.det ∣ (n : ℤ) := by simp [n]
  have en : B.det ∣ (n : ZHat) := by
    simpa only [RingHom.map_det,map_natCast] using! map_dvd (Int.castRingHom ZHat) hn
  rw [← index_colSpan_int A h]
  trans (colSpan C).index
  · symm
    refine index_colSpan_compatible _ (Col.mod_surjective n) _ (Col.mod_surjective n)
      (Col.mod_mulVec n B) (fun x hx => ?_)
    obtain ⟨y,rfl⟩ := (Col.mod_eq_zero n x).mp hx
    simpa only [Nat.cast_smul_eq_nsmul] using smul_mem_colSpan en y
  · refine index_colSpan_compatible _ (Col.mod_fromInt_surjective n)
      _ (Col.mod_fromInt_surjective n) (fun x => ?_) (fun x hx => ?_)
    · rw [AddMonoidHom.comp_apply, Col.fromInt_mulVec, Col.mod_mulVec]; rfl
    obtain ⟨y,rfl⟩ := (Col.mod_fromInt_eq_zero n x).mp hx
    simpa only [Nat.cast_smul_eq_nsmul] using smul_mem_colSpan hn y

lemma index_colSpan_congr [DecidableEq ι]
    {A B : Matrix ι ι R} (U V : (Matrix ι ι R)ˣ) (h : U.val * A = B * V.val) :
    (colSpan A).index = (colSpan B).index := by
  symm
  refine index_colSpan_compatible U.val.mulVecLin.toAddMonoidHom
    (mulVec_surjective_iff_isUnit.mpr U.isUnit) V.val.mulVec (mulVec_surjective_iff_isUnit.mpr V.isUnit)
    (fun x => ?_) (fun x hx => ?_)
  · change U.val *ᵥ (A *ᵥ x) = B *ᵥ (V.val *ᵥ x)
    rw [mulVec_mulVec, mulVec_mulVec,h]
  · have : x = 0 := mulVec_injective_of_isUnit U.isUnit (by rw [mulVec_zero]; exact hx)
    rw [this]
    exact zero_mem _

end OAI.NumberTheory.Transcendence.Modularity.LLC
