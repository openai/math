module

public import Mathlib.Algebra.Algebra.IsSimpleRing
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Module

/-!
# Quadratic Cayley–Hamilton structure

A common setting for calculations with 2x2 matrices and quaternions.
We only need elementary, element-wise Cayley–Hamilton structure
(no polynomial laws). This is part of JL for Modularity.

For such an algebra:
* The centralizer of a regular semisimple element is spanned by it and 1.
* A pair with invertible bracket generates.
* With such a pair, over a field, the algebra is simple;
  a map to any other such Cayley–Hamilton algebra is an isomorphism,
  respecting Cayley–Hamilton data.

We develop all these using a single operator `bridge x y` and
a few of its identities.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

/-- Element-wise degree-two Cayley–Hamilton data. -/
structure CH (R A : Type*) [CommRing R] [Ring A] [Algebra R A] where
  tr : A →ₗ[R] R
  det : A →*₀ R
  tr_one : tr 1 = 2
  tr_mul_comm (x y : A) : tr (x * y) = tr (y * x)
  char (x : A) : x ^ 2 - tr x • x + algebraMap R A (det x) = 0

namespace CH

section CommRing

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (P : CH R A)

/-- The basic example: 2x2 matrices. -/
def matrix (R : Type*) [CommRing R] : CH R (Matrix (Fin 2) (Fin 2) R) where
  tr := Matrix.traceLinearMap _ R R
  det := { Matrix.detMonoidHom with map_zero' := Matrix.det_zero }
  tr_one := by simp
  tr_mul_comm := Matrix.trace_mul_comm
  char x := by
    nontriviality R
    change x ^ 2 - x.trace • x + algebraMap _ _ x.det = 0
    simpa only [Matrix.charpoly_fin_two, map_add, map_sub, map_mul, map_pow,
      Polynomial.aeval_X, Polynomial.aeval_C, Algebra.smul_def]
      using Matrix.aeval_self_charpoly x

theorem matrix_tr (x : Matrix (Fin 2) (Fin 2) R) : (matrix R).tr x = x.trace := rfl
theorem matrix_det (x : Matrix (Fin 2) (Fin 2) R) : (matrix R).det x = x.det := rfl

/-- Characteristic pair. -/
def cp (x : A) : R × R := (P.tr x, P.det x)

/-- Discriminant for a trace-determinant pair. -/
def disc (p : R × R) : R := p.1 ^ 2 - 4 * p.2

/-- Characteristic pair action for variable change x → a+b*x. -/
def aff (a b : R) (p : R × R) : R × R :=
  (2 * a + b * p.1, a ^ 2 + a * b * p.1 + b ^ 2 * p.2)

theorem disc_eq_discrim (p : R × R) : disc p = discrim 1 (-p.1) p.2 := by
  simp [discrim, disc]

theorem disc_aff (a b : R) (p : R × R) : disc (aff a b p) = b ^ 2 * disc p := by
  dsimp [disc, aff]
  ring

theorem tr_scalar (a : R) : P.tr (a • 1) = 2 * a := by
  rw [map_smul, P.tr_one, smul_eq_mul, mul_comm]

theorem char' (x : A) : x * x - P.tr x • x + P.det x • (1 : A) = 0 := by
  rw [← sq, ← Algebra.algebraMap_eq_smul_one, P.char]

theorem isUnit_iff (x : A) : IsUnit x ↔ IsUnit (P.det x) := by
  refine ⟨(·.map P.det), fun h => ?_⟩
  let y := P.tr x • (1 : A) - x
  have hy : y * x = algebraMap R A (P.det x) := by
    rw [show y = _ - x from rfl, sub_mul, smul_mul_assoc, one_mul, ← sq,
      ← neg_sub, neg_eq_iff_add_eq_zero]
    exact P.char x
  have hc : Commute y x :=
    ((Commute.one_left x).smul_left (P.tr x)).sub_left (Commute.refl x)
  exact (hc.isUnit_mul_iff.mp (hy.symm ▸ h.map (algebraMap R A))).2

theorem cp_mul_comm (x y : A) : P.cp (x * y) = P.cp (y * x) :=
  Prod.ext (P.tr_mul_comm x y) (by simp [cp, mul_comm])

theorem cp_conj (g x : Aˣ) : P.cp (g * x * g⁻¹ : Aˣ) = P.cp x := by
  rw [Units.val_mul, P.cp_mul_comm, ← Units.val_mul, inv_mul_cancel_left]

theorem cp_conj' (g x : Aˣ) : P.cp (g⁻¹ * x * g : Aˣ) = P.cp x :=
  (inv_inv g) ▸ P.cp_conj g⁻¹ x

section Faithful

variable [FaithfulSMul R A]

theorem cp_aff (a b : R) (x : A) :
    P.cp (a • 1 + b • x) = aff a b (P.cp x) := by
  have ht : P.tr (a • 1 + b • x) = 2 * a + b * P.tr x := by
    rw [map_add, tr_scalar, map_smul, smul_eq_mul]
  refine Prod.ext ht ?_
  change P.det _ = a ^ 2 + a * b * P.tr x + b ^ 2 * P.det x
  apply FaithfulSMul.algebraMap_injective R A
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  have h := P.char' (a • 1 + b • x)
  rw [ht, add_mul] at h
  simp only [mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul] at h
  linear_combination (norm := module) h - b ^ 2 • P.char' x

theorem det_aff (a b : R) (x : A) :
    P.det (a • 1 + b • x) = a ^ 2 + a * b * P.tr x + b ^ 2 * P.det x :=
  congrArg Prod.snd (P.cp_aff a b x)

theorem det_scalar (a : R) : P.det (a • (1 : A)) = a ^ 2 := by
  simpa using P.det_aff a 0 0

theorem disc_cp_scalar (a : R) : disc (P.cp (a • (1 : A))) = 0 := by
  dsimp [disc, cp]
  rw [tr_scalar, det_scalar]
  ring

theorem tr_via_det (x : A) : P.tr x = P.det (1 + x) - P.det x - 1 := by
  have h := P.det_aff 1 1 x
  rw [one_smul, one_smul] at h
  rw [h]
  ring

end Faithful

/-! ### Bridge operator -/

/-- A useful projector-like operator for intertwiners. -/
def bridge (x y z : A) : A := x * z + z * y - P.tr x • z

theorem bridge_spec {x y : A} (h : P.cp x = P.cp y) (z : A) :
    x * P.bridge x y z = P.bridge x y z * y := by
  have hx := congrArg (· * z) (P.char' x)
  have hy := congrArg (z * ·) (P.char' y)
  rw [show P.tr y = P.tr x from congrArg Prod.fst h.symm,
    show P.det y = P.det x from congrArg Prod.snd h.symm] at hy
  simp only [bridge, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    mul_one, one_mul, mul_zero, zero_mul, mul_assoc] at hx hy ⊢
  linear_combination (norm := abel) hx - hy

theorem bridge_mem (x z : A) :
    ∃ a b : R, P.bridge x x z = a • 1 + b • x := by
  refine ⟨P.det x + P.det z - P.det (x + z), P.tr z, ?_⟩
  have h := P.char' (x + z)
  rw [map_add, add_mul, mul_add, mul_add] at h
  dsimp [bridge]
  linear_combination (norm := module) h - P.char' x - P.char' z

theorem bridge_sub (x y z w : A) :
    P.bridge x y (w * z) - w * P.bridge x y z = (x * w - w * x) * z := by
  simp only [bridge, mul_sub, mul_add, mul_smul_comm, sub_mul, mul_assoc]
  abel

theorem bridge_ne {x w : A} (hw : x * w ≠ w * x) (y : A) :
    ∃ z, P.bridge x y z ≠ 0 := by
  by_contra! h
  exact hw (sub_eq_zero.mp (by simpa [h] using (P.bridge_sub x y 1 w).symm))

/-- Trace-zero, discriminant-root element. -/
def delta (x : A) : A := (-P.tr x) • (1 : A) + (2 : R) • x

theorem tr_delta (x : A) : P.tr (P.delta x) = 0 := by
  rw [delta, map_add, tr_scalar, map_smul, smul_eq_mul, mul_neg, neg_add_cancel]

theorem commute_delta (x : A) : Commute x (P.delta x) :=
  ((Commute.one_right x).smul_right _).add_right ((Commute.refl x).smul_right _)

theorem det_delta [FaithfulSMul R A] (x : A) :
    P.det (P.delta x) = -disc (P.cp x) := by
  rw [delta, det_aff]
  dsimp [disc, cp]
  ring

theorem bridge_commute {x z : A} (h : Commute x z) :
    P.bridge x x z = P.delta x * z := by
  rw [bridge, ← h.eq, delta, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul,
    two_smul, neg_smul]
  abel

theorem sq_of_tr_zero {x : A} (h : P.tr x = 0) : x ^ 2 = (-P.det x) • (1 : A) := by
  rw [sq, neg_smul, eq_neg_iff_add_eq_zero]
  simpa [h] using P.char' x

theorem delta_sq [FaithfulSMul R A] (x : A) :
    (P.delta x) ^ 2 = disc (P.cp x) • (1 : A) := by
  rw [P.sq_of_tr_zero (P.tr_delta x), det_delta, neg_neg]

theorem bridge_surj [FaithfulSMul R A] {x z : A}
    (hx : IsUnit (disc (P.cp x))) (h : Commute x z) : ∃ y, P.bridge x x y = z := by
  have hu : IsUnit (P.delta x) := by rw [P.isUnit_iff, det_delta]; exact hx.neg
  refine ⟨(hu.unit⁻¹).val * z, ?_⟩
  have hc : Commute x hu.unit.val := P.commute_delta x
  rw [P.bridge_commute (hc.units_inv_right.mul_right h)]
  exact Units.mul_inv_cancel_left hu.unit z

/-- Centralizer is just the span in the regular semisimple case. -/
theorem commute_iff [FaithfulSMul R A] {x z : A} (hx : IsUnit (disc (P.cp x))) :
    Commute x z ↔ ∃ a b : R, z = a • 1 + b • x :=
  ⟨fun h => by obtain ⟨y,rfl⟩ := P.bridge_surj hx h; exact P.bridge_mem x y,
    by rintro ⟨a,b,rfl⟩; exact
      ((Commute.one_right x).smul_right a).add_right ((Commute.refl x).smul_right b)⟩

include P in
theorem subalgebra_mem_of_unit_bracket (S : Subalgebra R A)
    {x y : A} (hx : x ∈ S) (hy : y ∈ S) (h : IsUnit (x * y - y * x)) (z : A) : z ∈ S := by
  have hmem (z : A) : P.bridge x x z ∈ S := by
    obtain ⟨a,b,e⟩ := P.bridge_mem x z
    rw [e]
    exact add_mem (S.smul_mem S.one_mem a) (S.smul_mem hx b)
  obtain ⟨w,rfl⟩ : ∃ w, (x * y - y * x) * w = z := ⟨_, Units.mul_inv_cancel_left h.unit z⟩
  rw [← P.bridge_sub x x]
  exact sub_mem (hmem _) (mul_mem hy (hmem _))

include P in
theorem surjective_of_unit_bracket {B : Type*} [Ring B] [Algebra R B]
    {x y : B} (h : IsUnit (x * y - y * x)) (f : B →ₐ[R] A) : Function.Surjective f := by
  have hu : IsUnit (f x * f y - f y * f x) := by simpa using h.map f
  exact P.subalgebra_mem_of_unit_bracket f.range ⟨x,rfl⟩ ⟨y,rfl⟩ hu

end CommRing

section Field

variable {K A : Type*} [Field K] [Ring A] [Algebra K A] [Nontrivial A] (P : CH K A)

include P in
/-- If there is an invertible bracket, the algebra is simple. -/
theorem isSimpleRing {x y : A} (h : IsUnit (x * y - y * x)) : IsSimpleRing A := by
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => or_iff_not_imp_right.mpr fun hI => ?_
  have hn {z : A} (hz : z ∈ I) (hu : IsUnit z) : False := by
    obtain ⟨w, hw⟩ := hu.exists_left_inv
    exact hI (I.one_mem_iff.mp (hw ▸ I.mul_mem_left w z hz))
  have hzero {z : A} (hz : z ∈ I) : P.bridge x x z = 0 := by
    have hm : P.bridge x x z ∈ I := by
      rw [bridge, Algebra.smul_def]
      exact sub_mem (add_mem (I.mul_mem_left _ _ hz) (I.mul_mem_right _ _ hz))
        (I.mul_mem_left _ _ hz)
    obtain ⟨a,b,e⟩ := P.bridge_mem x z
    rw [e] at hm ⊢
    have hc := sub_mem (I.mul_mem_right _ y hm) (I.mul_mem_left y _ hm)
    rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      add_sub_add_left_eq_sub, smul_mul_assoc, mul_smul_comm, ← smul_sub, Algebra.smul_def] at hc
    have hb : b = 0 := by_contra fun hb => hn hc (((isUnit_iff_ne_zero.mpr hb).map _).mul h)
    rw [hb, zero_smul, add_zero, ← Algebra.algebraMap_eq_smul_one] at hm ⊢
    have ha : a = 0 := by_contra fun ha => hn hm ((isUnit_iff_ne_zero.mpr ha).map _)
    rw [ha, map_zero]
  refine bot_unique fun z hz => ?_
  have hz' : z = 0 := h.mul_right_inj.mp (by
    rw [mul_zero, ← P.bridge_sub x x, hzero hz, hzero (I.mul_mem_left _ _ hz),
      mul_zero, sub_self])
  exact hz'.symm ▸ zero_mem _

theorem commute_iff' {x z : A} (hx : disc (P.cp x) ≠ 0) :
    Commute x z ↔ ∃ a b : K, z = a • 1 + b • x :=
  P.commute_iff (isUnit_iff_ne_zero.mpr hx)

/-- Regular semisimple means noncentral if the algebra is noncommutative. -/
theorem noncommuting {x : A} (hx : disc (P.cp x) ≠ 0)
    (h : ∃ u v : A, u * v ≠ v * u) : ∃ y : A, x * y ≠ y * x := by
  by_contra! hc
  obtain ⟨u,v,h⟩ := h
  obtain ⟨a,b,rfl⟩ := (P.commute_iff' hx).mp (hc v)
  exact h (by
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, one_mul, mul_one,
      mul_smul_comm, smul_mul_assoc, hc])

theorem cp_unique {x : A} (hx : ∀ a : K, x ≠ a • (1 : A)) {t d : K}
    (h : x * x - t • x + d • 1 = 0) : P.cp x = (t,d) := by
  have hdiff : (P.tr x - t) • x = (P.det x - d) • (1 : A) := by
    linear_combination (norm := module) h - P.char' x
  have ht : P.tr x - t = 0 := by
    by_contra hne
    rw [← eq_inv_smul_iff₀ hne, smul_smul] at hdiff
    exact hx _ hdiff
  rw [ht, zero_smul, ← Algebra.algebraMap_eq_smul_one, eq_comm, map_eq_zero] at hdiff
  exact Prod.ext (sub_eq_zero.mp ht) (sub_eq_zero.mp hdiff)

theorem cp_of_sq {x : A} {a : K} (ha : ¬ IsSquare a) (h : x ^ 2 = a • (1 : A)) :
    P.cp x = (0,-a) := by
  apply P.cp_unique _ (by simp [← sq, h])
  rintro b rfl
  rw [smul_pow, one_pow, ← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one] at h
  exact ha (⟨b, ((algebraMap K A).injective h.symm).trans (sq b)⟩)

variable {B : Type*} [Ring B] [Algebra K B] [Nontrivial B]

theorem cp_map (Q : CH K B) {f : A →ₐ[K] B} (hf : Function.Injective f) (x : A) :
    Q.cp (f x) = P.cp x := by
  by_cases hx : ∀ a : K, f x ≠ a • (1 : B)
  · exact Q.cp_unique hx (by
      simpa only [map_mul, map_add, map_sub, map_smul, map_one, map_zero]
        using congrArg f (P.char' x))
  push Not at hx
  obtain ⟨a,ha⟩ := hx
  have : x = a • (1 : A) := hf (by rw [ha,map_smul,map_one])
  simp [this, cp, tr_one, det_scalar]

theorem cp_equiv (Q : CH K B) (e : A ≃ₐ[K] B) (x : A) :
    Q.cp (e x) = P.cp x :=
  P.cp_map Q (f := e.toAlgHom) e.injective x

include P in
theorem bijective_of_unit_bracket (Q : CH K B)
    {x y : A} (h : IsUnit (x * y - y * x)) (f : A →ₐ[K] B) : Function.Bijective f := by
  have := P.isSimpleRing h
  exact ⟨f.toRingHom.injective, Q.surjective_of_unit_bracket h f⟩

/-! ### Division case -/

/-- `det` is anisotropic. -/
def Aniso : Prop := ∀ x : A, P.det x = 0 → x = 0

omit [Nontrivial A] in
theorem aniso_iff : P.Aniso ↔ ∀ x : A, x ≠ 0 → IsUnit x := by
  simp only [P.isUnit_iff, isUnit_iff_ne_zero, Ne, not_imp_not, Aniso]

omit [Nontrivial A] [Nontrivial B] in
theorem aniso_equiv (Q : CH K B) (e : A ≃ₐ[K] B) :
    P.Aniso ↔ Q.Aniso := by
  rw [P.aniso_iff, Q.aniso_iff, e.surjective.forall]
  simp only [isUnit_map_iff, Ne, EmbeddingLike.map_eq_zero_iff]

variable {P}

namespace Aniso

omit [Nontrivial A] in
theorem isUnit (h : P.Aniso) {x : A} (hx : x ≠ 0) : IsUnit x :=
  P.aniso_iff.mp h _ hx

end Aniso

variable (P)

theorem det_sub_scalar (x : A) (a : K) :
    P.det (x - a • 1) = 1 * (a * a) + -(P.tr x) * a + P.det x := by
  rw [sub_eq_neg_add, ← neg_smul, ← one_smul K x, det_aff, one_smul]
  ring

variable {P}

namespace Aniso

theorem square_disc_iff [NeZero (2 : K)] (h : P.Aniso) (x : A) :
    IsSquare (disc (P.cp x)) ↔ ∃ a : K, x = a • 1 := by
  constructor
  · intro hx
    rw [disc_eq_discrim] at hx
    obtain ⟨a, ha⟩ := exists_quadratic_eq_zero one_ne_zero hx
    exact ⟨a, sub_eq_zero.mp (h _ (by rw [det_sub_scalar]; exact ha))⟩
  · rintro ⟨a,rfl⟩
    rw [disc_cp_scalar]; exact IsSquare.zero

theorem intertwine (h : P.Aniso) (hn : ∃ u v : A, u * v ≠ v * u)
    {x y : A} (hd : disc (P.cp x) ≠ 0) (he : P.cp x = P.cp y) :
    ∃ g : Aˣ, x * g.val = g.val * y := by
  obtain ⟨u,hu⟩ := P.noncommuting hd hn
  obtain ⟨z,hz⟩ := P.bridge_ne hu y
  exact ⟨(h.isUnit hz).unit, P.bridge_spec he z⟩

end Aniso

section Ordered

variable (P)
variable [LinearOrder K] [IsStrictOrderedRing K]

theorem disc_neg_of_pos (h : ∀ x, x ≠ 0 → 0 < P.det x)
    {x : A} (hx : disc (P.cp x) ≠ 0) : disc (P.cp x) < 0 := by
  rw [disc_eq_discrim]
  refine discrim_lt_zero one_ne_zero (fun a => (det_sub_scalar P x a) ▸ h _ ?_)
  rintro he
  exact hx (by rw [sub_eq_zero.mp he, disc_cp_scalar])

theorem pos_of_disc_neg {p : K × K} (h : disc p < 0) : 0 < p.2 := by
  unfold disc at h
  linarith [sq_nonneg p.1]

theorem pos_commute {x : A} {y : Aˣ}
    (hx : disc (P.cp x) < 0) (h : Commute x y.val) : 0 < P.det y := by
  have hd : disc (P.cp y) ≤ 0 := by
    obtain ⟨a,b,e⟩ := (P.commute_iff' hx.ne).mp h
    rw [e, cp_aff, disc_aff]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hx.le
  refine lt_of_le_of_ne ?_ (y.isUnit.map P.det).ne_zero.symm
  change (P.tr y) ^ 2 - 4 * P.det y ≤ 0 at hd
  linarith [sq_nonneg (P.tr y)]

end Ordered

theorem cp_from_sq (P : CH K A) [NeZero (2 : K)] (p : K × K)
    (ha : ¬ IsSquare (disc p)) (h : ∃ x : A, x ^ 2 = disc p • (1 : A)) :
    ∃ y, P.cp y = p := by
  obtain ⟨x,hx⟩ := h
  refine ⟨_, (P.cp_aff (p.1 / 2) (1 / 2) x).trans ?_⟩
  rw [P.cp_of_sq ha hx]
  have h2 := NeZero.ne (2 : K)
  ext <;> dsimp [aff,disc] <;> field_simp <;> ring

theorem disc_injective [NeZero (2 : K)] {p q : K × K}
    (h : p.1 = q.1) (hd : disc p = disc q) : p = q := by
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 ^ 2 by norm_num]
    exact pow_ne_zero _ (NeZero.ne _)
  exact Prod.ext h (by simpa [disc, h, h4] using hd)

end Field

section Descent

variable {R S : Type*} [CommRing R] [CommRing S]

theorem map_disc (i : R →+* S) (p : R × R) :
    i (disc p) = disc (p.map i i) := by simp [disc,map_ofNat]

theorem map_aff (i : R →+* S) (p : R × R) (a b : R) :
    (aff a b p).map i i = aff (i a) (i b) (p.map i i) := by simp [aff,map_ofNat]

variable {A B : Type*} [Ring A] [Ring B] [Algebra R A] [Algebra S B]

theorem cp_of_det [FaithfulSMul R A] [FaithfulSMul S B] (P : CH R A) (Q : CH S B)
    (i : R →+* S) (f : A →+* B) (h : ∀ x, Q.det (f x) = i (P.det x)) (x : A) :
    Q.cp (f x) = (P.cp x).map i i := by
  refine Prod.ext ?_ (h x)
  change Q.tr (f x) = i (P.tr x)
  rw [Q.tr_via_det, P.tr_via_det, map_sub, map_one, map_sub, ← h, ← h, map_add f, map_one f]

theorem cp_matrix_map (i : R →+* S) (x : Matrix (Fin 2) (Fin 2) R) :
    (matrix S).cp (x.map i) = ((matrix R).cp x).map i i :=
  Prod.ext (AddMonoidHom.map_trace i x).symm (i.map_det x).symm

variable [Algebra R S] [Algebra R B] [IsScalarTower R S B]

/-- Determinant descent. -/
theorem descent [FaithfulSMul R S] [FaithfulSMul S B]
    (Q : CH S B) (f : A →ₐ[R] B) (hf : Function.Injective f) (d : A → R)
    (hd : ∀ x, Q.det (f x) = algebraMap R S (d x)) :
    ∃ P : CH R A, ∀ x, P.det x = d x := by
  let t (x : A) := d (1 + x) - d x - 1
  have ht (x) : Q.tr (f x) = algebraMap R S (t x) := by
    rw [Q.tr_via_det]
    simp only [t, map_sub, map_one, ← hd, map_add]
  have hi := FaithfulSMul.algebraMap_injective R S
  let tr : A →ₗ[R] R :=
    { toFun := t
      map_add' x y := hi (by rw [map_add, ← ht, ← ht, ← ht, map_add, map_add])
      map_smul' a x := hi (by
        change algebraMap R S (t (a • x)) = algebraMap R S (a * t x)
        rw [map_mul, ← ht, ← ht, map_smul, ← algebraMap_smul S, map_smul, smul_eq_mul]) }
  let det : A →*₀ R :=
    { toFun := d
      map_one' := hi (by rw [← hd, map_one, map_one, map_one])
      map_mul' x y := hi (by rw [map_mul, ← hd, ← hd, ← hd, map_mul, map_mul])
      map_zero' := hi (by rw [← hd, map_zero, map_zero, map_zero]) }
  refine ⟨⟨tr, det, hi ?_, fun x y => hi ?_, fun x => hf ?_⟩, fun x => rfl⟩
  · change algebraMap R S (t 1) = _
    rw [← ht, map_one, Q.tr_one, map_ofNat]
  · change algebraMap R S (t _) = algebraMap R S (t _)
    rw [← ht, ← ht, map_mul f, map_mul f, Q.tr_mul_comm]
  · change f (_ - t x • x + algebraMap _ _ (d x)) = _
    rw [map_zero, map_add, map_sub, map_pow, map_smul, f.commutes,
      IsScalarTower.algebraMap_apply R S, ← algebraMap_smul S, ← hd, ← ht, Q.char]

end Descent

/-! ### Regular semisimple 2x2 matrices -/

section Matrix

open Matrix

abbrev M2 (R : Type*) := Matrix (Fin 2) (Fin 2) R

variable {R : Type*} [CommRing R]

/-- Companion matrix. -/
def companion (p : R × R) : M2 R := !![0,-p.2;1,p.1]

theorem cp_companion (p : R × R) : (matrix R).cp (companion p) = p := by
  simp [cp, matrix_tr, matrix_det, companion, trace_fin_two, det_fin_two]

private def frame (x : M2 R) (a b : R) : M2 R :=
  !![a, x 0 0 * a + x 0 1 * b; b, x 1 0 * a + x 1 1 * b]

private theorem frame_mul (x : M2 R) (a b : R) :
    x * frame x a b = frame x a b * companion ((matrix R).cp x) := by
  ext i j
  rw [mul_apply, mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [frame, companion, cp, matrix_tr, matrix_det, trace_fin_two, det_fin_two] <;> ring

theorem companion_conj [IsLocalRing R] {x : M2 R} (h : IsUnit (disc ((matrix R).cp x))) :
    ∃ g : (M2 R)ˣ, x * g.val = g.val * companion ((matrix R).cp x) := by
  have e : disc ((matrix R).cp x) =
      (frame x 1 1).det * (x 1 1 - x 0 0) +
      (frame x 1 0).det * (x 0 0 - x 1 1 + 4 * x 0 1) +
      (frame x 0 1).det * (x 0 0 - x 1 1) := by
    simp [disc, cp, matrix_tr, matrix_det, trace_fin_two, det_fin_two, frame]
    ring
  obtain ⟨a,b,hg⟩ : ∃ a b, IsUnit ((frame x a b).det) := by
    rw [e] at h
    rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add h with h | h
    · rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add h with h | h
      · exact ⟨_, _, ((Commute.all _ _).isUnit_mul_iff.mp h).1⟩
      · exact ⟨_, _, ((Commute.all _ _).isUnit_mul_iff.mp h).1⟩
    · exact ⟨_, _, ((Commute.all _ _).isUnit_mul_iff.mp h).1⟩
  exact ⟨(((matrix R).isUnit_iff _).mpr hg).unit, frame_mul ..⟩

theorem matrix_conj [IsLocalRing R] {x y : M2 R}
    (h : IsUnit (disc ((matrix R).cp x))) (he : (matrix R).cp x = (matrix R).cp y) :
    ∃ g : (M2 R)ˣ, x * g.val = g.val * y := by
  obtain ⟨u,hu⟩ := companion_conj h
  obtain ⟨v,hv⟩ := companion_conj (he ▸ h)
  refine ⟨u * v⁻¹, ?_⟩
  rw [Units.val_mul, ← mul_assoc, hu, he, v.mul_inv_eq_iff_eq_mul, mul_assoc _ y _, hv,
    mul_assoc, ← mul_assoc (v⁻¹).val, Units.inv_mul, one_mul]

theorem disc_square_of_triangular (x : M2 R) (h : x 1 0 = 0) :
    IsSquare (disc ((matrix R).cp x)) := by
  refine ⟨x 0 0 - x 1 1, ?_⟩
  simp [disc, cp, matrix_tr, matrix_det, trace_fin_two, det_fin_two, h]
  ring

end Matrix

/-! ### Unit-form conjugacy -/

/-- Regular semisimple conjugacy classification, in the form needed for JL. -/
def Conjugacy {K A : Type*} [Field K] [Ring A] [Algebra K A] (P : CH K A) : Prop :=
  ∀ x y : Aˣ, disc (P.cp x) ≠ 0 → P.cp x = P.cp y → ∃ g : Aˣ, g⁻¹ * x * g = y

theorem matrix_conjugacy (K : Type*) [Field K] : (matrix K).Conjugacy := by
  intro x y hx he
  obtain ⟨g,hg⟩ := matrix_conj (isUnit_iff_ne_zero.mpr hx) he
  exact ⟨g, by rw [mul_assoc, inv_mul_eq_iff_eq_mul]; exact Units.ext hg⟩

theorem Aniso.conjugacy {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [Nontrivial A] {P : CH K A} (h : P.Aniso) (hn : ∃ u v : A, u * v ≠ v * u) :
    P.Conjugacy := by
  intro x y hx he
  obtain ⟨g,hg⟩ := h.intertwine hn hx he
  exact ⟨g, by rw [mul_assoc, inv_mul_eq_iff_eq_mul]; exact Units.ext hg⟩

end CH

end OAI.NumberTheory.Transcendence.Modularity
