module

public import Mathlib.RingTheory.AdjoinRoot

/-! # Truncated polynomials -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open Polynomial

/-- Jets of length `n` with coefficients in `R`. -/
def Jet (n : ℕ) (R : Type*) [CommRing R] := AdjoinRoot (X ^ n : R[X])

namespace Jet

variable {n m : ℕ} {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

instance : CommRing (Jet n R) := inferInstanceAs (CommRing (AdjoinRoot _))

instance [Algebra S R] : Algebra S (Jet n R) :=
  inferInstanceAs (Algebra S (AdjoinRoot _))

variable [Algebra S R] [Algebra T R] [Algebra T S] [IsScalarTower T S R] in
instance : IsScalarTower T S (Jet n R) :=
  inferInstanceAs (IsScalarTower T S (AdjoinRoot _))

/-- Constants. -/
def con (n : ℕ) : R →+* Jet n R := algebraMap _ _

lemma smul_def (r : R) (p : Jet n R) : r • p = con n r * p := Algebra.smul_def ..

lemma algebraMap_eq : algebraMap R (Jet n R) = con n := rfl

lemma algebraMap_apply [Algebra S R] (s : S) :
    algebraMap S (Jet n R) s = con n (algebraMap S R s) := rfl

/-- Indeterminate. -/
def ind : Jet n R := AdjoinRoot.root _

def trunc (n : ℕ) : R[X] →ₐ[R] Jet n R := aeval ind

@[simp] lemma trunc_C (r : R) : trunc n (C r) = con n r := aeval_C ..

@[simp] lemma trunc_X : trunc n (X : R[X]) = ind := aeval_X _

private lemma trunc_def (p : R[X]) : trunc n p = AdjoinRoot.mk _ p :=
  AdjoinRoot.aeval_eq ..

lemma trunc_eq_zero {p : R[X]} : trunc n p = 0 ↔ X ^ n ∣ p := by
  rw [trunc_def]
  exact AdjoinRoot.mk_eq_zero

lemma trunc_eq {p q : R[X]} : trunc n p = trunc n q ↔ X ^ n ∣ p - q := by
  rw [← trunc_eq_zero, map_sub, sub_eq_zero]

lemma trunc_eq_iff {p q : R[X]} :
    trunc n p = trunc n q ↔ ∀ i : Fin n, p.coeff i = q.coeff i := by
  rw [trunc_eq, X_pow_dvd_iff]
  simp [sub_eq_zero, Fin.forall_iff]

@[simp] lemma ind_pow : (ind : Jet n R) ^ n = 0 := by
  rw [← trunc_X, ← map_pow, trunc_eq_zero]

/-- Remainder. -/
def rem : Jet n R →ₗ[R] R[X] := AdjoinRoot.modByMonicHom (monic_X_pow n)

@[simp] lemma trunc_rem (p : Jet n R) : trunc n (rem p) = p := by
  rw [trunc_def]
  exact AdjoinRoot.mk_leftInverse (monic_X_pow n) p

lemma trunc_surj : Function.Surjective (trunc n (R := R)) :=
  fun p => ⟨_, trunc_rem p⟩

/-- Coefficient at `i < n`. -/
def cf (i : Fin n) : Jet n R →ₗ[R] R := (lcoeff R i).comp rem

@[simp] lemma cf_trunc (p : R[X]) (i : Fin n) : cf i (trunc n p) = p.coeff i :=
  trunc_eq_iff.mp (trunc_rem _) i

@[ext] lemma ext {p q : Jet n R} (h : ∀ i, cf i p = cf i q) : p = q := by
  rw [← trunc_rem p, ← trunc_rem q]
  exact trunc_eq_iff.mpr h

@[simp] lemma cf_con (r : R) (i : Fin n) :
    cf i (con n r) = if i.val = 0 then r else 0 := by
  rw [← trunc_C, cf_trunc, coeff_C]

@[simp] lemma cf_one (i : Fin n) :
    cf i (1 : Jet n R) = if i.val = 0 then 1 else 0 := by simpa using cf_con (1:R) i

@[simp] lemma cf_ind_pow (i : Fin n) (j : ℕ) :
    cf i ((ind : Jet n R) ^ j) = if i.val = j then 1 else 0 := by
  rw [← trunc_X, ← map_pow, cf_trunc, coeff_X_pow]

@[simp] lemma cf_ind (i : Fin n) : cf i (ind : Jet n R) = if i.val = 1 then 1 else 0 := by
  simpa only [pow_one] using cf_ind_pow (R := R) i 1

@[simp] lemma cf_con_mul (r : R) (p : Jet n R) (i : Fin n) :
    cf i (con n r * p) = r * cf i p := by rw [← smul_def, map_smul, smul_eq_mul]

@[simp] lemma cf_mul_con (r : R) (p : Jet n R) (i : Fin n) :
    cf i (p * con n r) = cf i p * r := by rw [mul_comm, cf_con_mul, mul_comm]

@[simp] lemma cf_smul [Algebra S R] (s : S) (p : Jet n R) (i : Fin n) :
    cf i (s • p) = s • cf i p := LinearMap.map_smul_of_tower ..

/-- Assemble a jet from coefficients. -/
def pack (a : Fin n → R) : Jet n R :=
  ∑ i, con n (a i) * ind ^ i.val

@[simp] lemma cf_pack (a : Fin n → R) (i : Fin n) :
    cf i (pack a) = a i := by simp [pack, Fin.val_inj]

@[simp] lemma pack_cf (p : Jet n R) : pack (cf · p) = p := by ext; simp

lemma expand (p : Jet n R) :
    p = ∑ i, con n (cf i p) * ind ^ i.val :=
  (pack_cf p).symm

def coordinates : Jet n R ≃ₗ[R] (Fin n → R) where
  toFun p i := cf i p
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp
  invFun := pack
  left_inv := pack_cf
  right_inv a := by ext; simp

@[simp] lemma coordinates_apply (p : Jet n R) (i : Fin n) :
    coordinates p i = cf i p := rfl

@[simp] lemma coordinates_symm_apply (a : Fin n → R) :
    coordinates.symm a = pack a := rfl

lemma cf_mul (p q : Jet n R) (i : Fin n) :
    cf i (p * q) = ∑ j : Fin n, cf i (p * ind ^ j.val) * cf j q := by
  conv_lhs => rw [expand q, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (con n (cf j q)), ← mul_assoc, cf_mul_con]

def diff (i : Fin n) (j : ℕ) : Fin n := ⟨i.val-j, by omega⟩


@[simp] lemma diff_val (i : Fin n) (j : ℕ) : (diff i j).val = i.val - j := rfl

lemma cf_mul_ind_pow (p : Jet n R) (i : Fin n) (j : ℕ) :
    cf i (p * ind ^ j) = if j ≤ i.val then cf (diff i j) p else 0 := by
  obtain ⟨p, rfl⟩ := trunc_surj p
  rw [← trunc_X, ← map_pow, ← map_mul, cf_trunc, cf_trunc, coeff_mul_X_pow', diff_val]

lemma convolution (p q : Jet n R) (i : Fin n) :
    cf i (p * q) = ∑ j : Fin n, if j.val ≤ i.val then cf (diff i j) p * cf j q else 0 := by
  simp [cf_mul p q, cf_mul_ind_pow, ite_mul]

lemma pow_nil {p : Jet n R} (h : ind ∣ p) : p ^ n = 0 :=
  zero_dvd_iff.mp (by simpa only [ind_pow] using pow_dvd_pow_of_dvd h n)

section lift

variable (f : R →+* S) {y : S} (hy : y ^ n = 0)

/-- Substitute a nilpotent. -/
def lift (hy : y ^ n = 0) : Jet n R →+* S :=
  AdjoinRoot.lift f y (by simpa)

@[simp] lemma lift_con (r : R) : lift f hy (con n r) = f r :=
  AdjoinRoot.lift_of _

@[simp] lemma lift_ind : lift f hy ind = y := AdjoinRoot.lift_root _

lemma lift_trunc (p : R[X]) : lift f hy (trunc n p) = p.eval₂ f y := by
  rw [trunc_def]
  exact AdjoinRoot.lift_mk ..

end lift

lemma ring_ext {F G : Type*} [FunLike F (Jet n R) S] [RingHomClass F (Jet n R) S]
    [FunLike G (Jet n R) S] [RingHomClass G (Jet n R) S] (f : F) (g : G)
    (hc : ∀ r, f (con n r) = g (con n r))
    (hi : f ind = g ind) (p : Jet n R) : f p = g p := by
  rw [expand p]; simp only [map_sum, map_mul, hc, map_pow, hi]

lemma lift_apply (f : R →+* S) {y : S} (hy : y ^ n = 0) (p : Jet n R) :
    lift f hy p = ∑ i : Fin n, f (cf i p) * y ^ i.val := by
  conv_lhs => rw [expand p]
  simp

section

variable (n) [NeZero n]

/-- Constant term. -/
def augmentation : Jet n R →+* R :=
  lift (RingHom.id _) (zero_pow (NeZero.ne n))

@[simp] lemma augmentation_con (r : R) : augmentation n (con n r) = r :=
  lift_con ..

@[simp] lemma augmentation_ind : augmentation n (R := R) ind = 0 :=
  lift_ind ..

variable {n}

lemma augmentation_eq (p : Jet n R) : augmentation n p = cf 0 p := by
  rw [augmentation, lift_apply]
  simp [zero_pow_eq]

lemma cf_zero_mul (p q : Jet n R) :
    cf 0 (p*q) = cf 0 p * cf 0 q := by simp only [← augmentation_eq, map_mul]

lemma ind_dvd {p : Jet n R} : ind ∣ p ↔ cf 0 p = 0 := by
  constructor
  · rintro ⟨p, rfl⟩; simp [← augmentation_eq]
  obtain ⟨p, rfl⟩ := trunc_surj p
  rw [cf_trunc, Fin.val_zero, ← X_dvd_iff, ← trunc_X]
  exact map_dvd _

lemma unit {p : Jet n R} : IsUnit p ↔ IsUnit (cf 0 p) := by
  refine ⟨fun h => augmentation_eq p ▸ h.map (augmentation n), fun h => ?_⟩
  have nil : IsNilpotent (p - con n (cf 0 p)) :=
    ⟨_, pow_nil (ind_dvd.mpr (by simp))⟩
  simpa using nil.isUnit_add_left_of_commute (h.map (con n)) (Commute.all ..)

end

section

variable [Algebra R S] {y : S} (hy : y ^ n = 0)

def subst (hy : y ^ n = 0) : Jet n R →ₐ[R] S where
  __ := lift (algebraMap R S) hy
  commutes' r := lift_con _ hy r

@[simp] lemma subst_con (r : R) : subst hy (con n r) = algebraMap R S r :=
  lift_con _ hy ..

@[simp] lemma subst_ind : subst (R := R) hy ind = y := lift_ind _ hy ..

lemma subst_trunc (p : R[X]) : subst hy (trunc n p) = aeval y p :=
  lift_trunc _ hy ..

lemma subst_apply (p : Jet n R) :
    subst hy p = ∑ i : Fin n, algebraMap R S (cf i p) * y ^ i.val :=
  lift_apply _ hy ..

end

@[simp] lemma subst_id (p : Jet n R) : subst (ind_pow (n := n) (R := R)) p = p :=
  ring_ext _ (RingHom.id _) (by simp [algebraMap_eq]) (by simp) p

section lower

variable (h : m ≤ n)

lemma ind_pow_of_le (h : m ≤ n) : (ind : Jet m R) ^ n = 0 :=
  pow_eq_zero_of_le h ind_pow

def lower (h : m ≤ n) : Jet n R →ₐ[R] Jet m R := subst (ind_pow_of_le h)

@[simp] lemma lower_con (r : R) : lower h (con n r) = con m r :=
  subst_con (ind_pow_of_le h) r

@[simp] lemma lower_ind : lower (R := R) h ind = ind :=
  subst_ind (ind_pow_of_le h)

@[simp] lemma lower_trunc (p : R[X]) : lower h (trunc n p) = trunc m p :=
  subst_trunc (ind_pow_of_le h) p

@[simp] lemma cf_lower (p : Jet n R) (i : Fin m) :
    cf i (lower h p) = cf (Fin.castLE h i) p := by
  obtain ⟨p, rfl⟩ := trunc_surj p
  simp

end lower

section

variable (f : R →+* S)

/-- Change coefficients. -/
def extend : Jet n R →+* Jet n S :=
  lift ((con n).comp f) ind_pow

@[simp] lemma extend_con (r : R) :
    extend f (con n r) = con n (f r) := lift_con ((con n).comp f) ind_pow _

@[simp] lemma extend_ind : extend (n := n) f ind = ind :=
  lift_ind ((con n).comp f) ind_pow

@[simp] lemma cf_extend (p : Jet n R) (i : Fin n) :
    cf i (extend f p) = f (cf i p) := by
  rw [extend, lift_apply]
  simp [Fin.val_inj]

lemma extend_inj (h : Function.Injective f) :
    Function.Injective (extend (n := n) f) := by
  intro p q hpq
  ext i
  apply h
  rw [← cf_extend, ← cf_extend, hpq]

@[simp] lemma extend_trunc (p : R[X]) : extend f (trunc n p) = trunc n (p.map f) := by
  ext; simp

lemma extend_eq (p : Jet n R) (q : Jet n S) :
    extend f p = q ↔ ∀ i, f (cf i p) = cf i q := by
  rw [Jet.ext_iff]; simp

end

/-- Switch the order of two jets. -/
def swap : Jet n (Jet m R) →+* Jet m (Jet n R) :=
  lift (extend (con n)) (show con m (ind : Jet n R) ^ n = 0 by rw [← map_pow]; simp)

@[simp] lemma swap_con (p : Jet m R) : swap (con n p) = extend (con n) p := by
  rw [swap, lift_con]

@[simp] lemma swap_ind : swap (ind : Jet n (Jet m R)) = con m ind := by
  rw [swap, lift_ind]

@[simp] lemma cf_swap (p : Jet n (Jet m R)) (i : Fin n) (j : Fin m) :
    cf i (cf j (swap p)) = cf j (cf i p) := by
  rw [swap, lift_apply]
  simp [← map_pow, Fin.val_inj]

@[simp] lemma swap_swap (p : Jet n (Jet m R)) : swap (swap p) = p := by
  ext; simp

end OAI.NumberTheory.ShaFiniteness.Jets.Jet
