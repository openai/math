module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIExHyp
public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIExForm
import Mathlib.RingTheory.MvPolynomial.EulerIdentity


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Ex

open Arith Filter Matrix

variable {R S K I : Type} [CommRing R] [CommRing S] [Field K] [Fintype I]

/-! ## Matrix of a quadratic -/

section

open MvPolynomial

def hess (f : MvPolynomial I R) : Matrix I I R :=
  .of fun i j => constantCoeff (pderiv j (pderiv i f))

omit [Fintype I] in
lemma hess_map (f : MvPolynomial I R) (a : R →+* S) :
    hess (MvPolynomial.map a f) = (hess f).map a := by
  ext; simp [hess, pderiv_map]

omit [Fintype I] in
lemma pderiv_comm (i j) (f : MvPolynomial I R) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C => simp
  | add => simp [*]
  | mul_X =>
    simp only [pderiv_mul, map_add, *]
    have h (i j k : I) : pderiv i (pderiv j (X k : MvPolynomial I R)) = 0 := by
      rw [pderiv_X, Pi.single_apply]; split <;> simp
    rw [h, h]
    abel

omit [Fintype I] in
lemma hess_symm (f : MvPolynomial I R) : (hess f).IsSymm := by
  ext; simp [hess, pderiv_comm]

omit [Fintype I] in
lemma pderiv2 {f : MvPolynomial I R} (h : f.IsHomogeneous 2) (i j) :
    pderiv j (pderiv i f) = C (hess f i j) :=
  totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous _).mpr h.pderiv.pderiv)

lemma hess_mul {f : MvPolynomial I R} (h : f.IsHomogeneous 2) (x) (i) :
    (hess f *ᵥ x) i = eval x (pderiv i f) := by
  have e : (pderiv i f).IsHomogeneous 1 := h.pderiv
  rw [mulVec, dotProduct_comm]
  simpa [pderiv2 h, dotProduct] using congrArg (eval x) e.sum_X_mul_pderiv

lemma hess_dot {f : MvPolynomial I R} (h : f.IsHomogeneous 2) (x) :
    x ⬝ᵥ hess f *ᵥ x = 2 * eval x f := by
  simpa [hess_mul h, dotProduct, nsmul_eq_mul] using congrArg (eval x) h.sum_X_mul_pderiv

end

lemma dot_comm {Q : Matrix I I R} (h : Q.IsSymm) (x y) :
    x ⬝ᵥ Q *ᵥ y = y ⬝ᵥ Q *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]

lemma dot_expand {Q : Matrix I I R} (h : Q.IsSymm) (x y) :
    (x+y) ⬝ᵥ Q *ᵥ (x+y) = x ⬝ᵥ Q *ᵥ x + 2 * (x ⬝ᵥ Q *ᵥ y) + y ⬝ᵥ Q *ᵥ y := by
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, dot_comm h y x, two_mul]
  abel

lemma dot_transform (P Q : Matrix I I R) (x y) :
    x ⬝ᵥ transform P Q *ᵥ y = (P *ᵥ x) ⬝ᵥ Q *ᵥ (P *ᵥ y) := by
  rw [transform, mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec]

lemma dot_ext [CharZero K] {Q Q' : Matrix I I K} (h : Q.IsSymm) (h' : Q'.IsSymm)
    (e : ∀ x, x ⬝ᵥ Q *ᵥ x = x ⬝ᵥ Q' *ᵥ x) : Q = Q' := by
  classical
  have d (x y) := e (x+y)
  simp only [dot_expand h, dot_expand h', e, add_left_inj, add_right_inj,
    mul_right_inj' (by norm_num : (2 : K) ≠ 0)] at d
  ext i j
  simpa using d (Pi.single i 1) (Pi.single j 1)

/-! ## Single quadric -/

abbrev two : Deg := ⟨2, le_rfl⟩

section

variable {m : ℕ} [EquationTests]

lemma det_quad {f : Form two m K} (hf : f.Good) (h : (2:K) ≠ 0) :
    (hess (f 0)).det ≠ 0 := by
  intro hd
  obtain ⟨x, hx, e⟩ := exists_mulVec_eq_zero_iff.mpr hd
  have hj := (jac _).mp hf K (RingHom.id _) x hx
  rw [Eqns.map_id] at hj
  have d (i) : MvPolynomial.eval x (MvPolynomial.pderiv i (f 0)) = 0 := by
    rw [← hess_mul (f.homog 0), e]; rfl
  exact hj (val_zero (by simpa [two]) d) d

variable [NumberField K]

lemma unimodular_quad {f : Form two m K} {v} (h : Target f v 1)
    (h2 : (2 : IsLocalRing.ResidueField (Op v)) ≠ 0) :
    Unimodular (hess (f 0)) v := by
  obtain ⟨F, hF, e, t⟩ := h
  obtain ⟨P, he⟩ := (lin _ _).surjective e.symm
  let B := hess (F 0)
  have eq : transform P.val (hess ((f.map (embed v)) 0)) = hess ((F.map (incl v)) 0) := by
    refine dot_ext (transform_symm _ (hess_symm _)) (hess_symm _) (fun x => ?_)
    rw [dot_transform, hess_dot ((f.map _).homog 0), hess_dot ((F.map _).homog 0),
      ← lin_apply P, he]
    congr 1
    simpa only [one_mul, LinearEquiv.apply_symm_apply] using (t (e.symm x)).symm
  simp only [Eqns.map_apply, hess_map] at eq
  refine ⟨P.val, ?_⟩
  rw [eq]

  refine ⟨fun i j => Local.mem_integers.mp (B i j).2, ?_⟩
  change ‖((incl v).mapMatrix B).det‖ = 1
  rw [← RingHom.map_det]
  change ‖B.det‖ = 1
  apply Local.isUnit_iff_norm.mp
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  rw [RingHom.map_det]
  have := det_quad (hF.map (red v)) h2
  rw [Eqns.map_apply, hess_map] at this
  exact this

lemma quad_fin [Gauge.MinkowskiLaws.{0, 0}] :
    Finiteness two m K := by
  apply fin_of_normalized
  intro f hf hg
  obtain ⟨T, hT, code, h⟩ := finite_form _ (fun n => hess_symm _)
    (fun n => det_quad (hf n) (by norm_num))
    ((hg.and (eventual_nat (show 2 ≠ 0 by decide))).mono fun v hv n => unimodular_quad (hv.1 n)
      (by simpa using hv.2))
  apply (Stable.finite_range code (Set.toFinite _)).mono
  intro i j e
  obtain ⟨P, hP⟩ := h _ _ e.symm
  refine ⟨lin _ _ P, 1, one_ne_zero, fun x => ?_⟩
  rw [lin_apply, one_mul]
  apply mul_left_cancel₀ (by norm_num : (2 : K) ≠ 0)
  rw [val, val, ← hess_dot ((f j).homog 0), ← hess_dot ((f i).homog 0),
    ← dot_transform, hP]

end

/-! ## Pencils -/

abbrev pair (m : ℕ) : Format :=
  ⟨m, 2, fun _ => 2, fun _ => le_rfl⟩

namespace Pair

abbrev Ind (m : ℕ) := Fin (m+3)
abbrev Mat (m : ℕ) (R : Type) := Matrix (Ind m) (Ind m) R
abbrev Pencil (m : ℕ) (R : Type) := Fin 2 → Mat m R

variable {m : ℕ}

def castP (a : R →+* S) (Q : Pencil m R) : Pencil m S :=
  fun i => (Q i).map a

lemma castP_comp {T : Type} [CommRing T] (b : S →+* T) (a : R →+* S) (Q : Pencil m R) :
    castP (b.comp a) Q = castP b (castP a Q) := rfl

@[simp] lemma castP_id (Q : Pencil m R) : castP (RingHom.id _) Q = Q := rfl

lemma castP_injective {a : R →+* S} (h : Function.Injective a) :
    Function.Injective (castP (m := m) a) := by
  intro Q Q' e
  ext i j k
  exact h (congrArg (fun Q => Q i j k) e)

def pull (P : GL (Ind m) R) (Q : Pencil m R) : Pencil m R :=
  fun i => transform P.val (Q i)

lemma castP_pull (a : R →+* S) (P : GL (Ind m) R) (Q) :
    castP a (pull P Q) = pull (GeneralLinearGroup.map a P) (castP a Q) :=
  funext fun _ => map_transform ..

lemma pull_mul (P P' : GL (Ind m) R) (Q) :
    pull (P * P') Q = pull P' (pull P Q) :=
  funext fun _ => transform_mul ..

@[simp] lemma pull_one (Q : Pencil m R) : pull 1 Q = Q :=
  funext fun _ => transform_one ..

def comb (Q : Pencil m R) (u : Fin 2 → R) : Mat m R :=
  u 0 • Q 0 + u 1 • Q 1

lemma comb_symm {Q : Pencil m R} (h : ∀ i, (Q i).IsSymm) (u) :
    (comb Q u).IsSymm :=
  ((h 0).smul _).add ((h 1).smul _)

lemma map_comb (a : R →+* S) (Q : Pencil m R) (u) :
    (comb Q u).map a = comb (castP a Q) (a ∘ u) := by
  ext; simp [comb, castP]

lemma comb_vec (Q : Pencil m R) (u x) :
    comb Q u *ᵥ x = u 0 • (Q 0 *ᵥ x) + u 1 • (Q 1 *ᵥ x) := by
  rw [comb, add_mulVec, smul_mulVec, smul_mulVec]

lemma comb_pull (P : GL (Ind m) R) (Q) (u) :
    comb (pull P Q) u = transform P.val (comb Q u) := by
  simp [comb, pull, transform, mul_add, add_mul]

variable [DecidableEq I] in
def tr (A : GL I R) : GL I R :=
  ((isUnit_transpose _).mpr (Units.isUnit A)).unit

variable [DecidableEq I] in
@[simp] lemma tr_tr (A : GL I R) : tr (tr A) = A :=
  Units.ext (transpose_transpose _)

def tilt (A : GL (Fin 2) R) (Q : Pencil m R) : Pencil m R :=
  fun i => comb Q (A.val i)

lemma castP_tilt (a : R →+* S) (A) (Q : Pencil m R) :
    castP a (tilt A Q) = tilt (GeneralLinearGroup.map a A) (castP a Q) :=
  funext fun _ => map_comb ..

lemma tilt_pull (A P) (Q : Pencil m R) :
    tilt A (pull P Q) = pull P (tilt A Q) :=
  funext fun _ => comb_pull ..

lemma comb_tilt_vec (A) (Q : Pencil m R) (u) :
    comb (tilt A Q) u = comb Q (u ᵥ* A.val) := by
  simp [comb, tilt, vecMul, dotProduct, Fin.sum_univ_two, add_smul, smul_add, smul_smul]
  abel

lemma comb_tilt (A) (Q : Pencil m R) (u) :
    comb (tilt A Q) u = comb Q (lin _ _ (tr A) u) := by
  rw [comb_tilt_vec, lin_apply, ← mulVec_transpose]; rfl

lemma tilt_mul (A B) (Q : Pencil m R) :
    tilt (A * B) Q = tilt A (tilt B Q) :=
  funext fun _ => (comb_tilt_vec ..).symm

@[simp] lemma tilt_one (Q : Pencil m R) : tilt 1 Q = Q := by
  funext i; fin_cases i <;> simp [tilt, comb]

def values (Q : Pencil m R) (x : Ind m → R) : Fin 2 → R :=
  fun i => x ⬝ᵥ Q i *ᵥ x

lemma values_tilt (A) (Q : Pencil m R) (x) :
    values (tilt A Q) x = lin _ _ A (values Q x) := by
  funext i
  rw [values, tilt, comb_vec, dotProduct_add, dotProduct_smul, dotProduct_smul, lin_apply]
  simp [mulVec, values, dotProduct, Fin.sum_univ_two]

def RegularAt (Q : Pencil m K) : Prop :=
  ∀ (u : Fin 2 → K), u ≠ 0 → ∀ x, x ≠ 0 → comb Q u *ᵥ x = 0 → values Q x ≠ 0

lemma RegularAt.tiltP {Q : Pencil m K} (h : RegularAt Q) (A) :
    RegularAt (tilt A Q) := by
  intro u hu x hx
  rw [comb_tilt, values_tilt]
  simpa using h (lin _ _ (tr A) u) (by simpa) x hx

structure Regular (Q : Pencil m K) : Prop where
  symm : ∀ i, (Q i).IsSymm
  ext {L : Type} [Field L] (a : K →+* L) : RegularAt (castP a Q)

lemma Regular.here {Q : Pencil m K} (h : Regular Q) : RegularAt Q :=
  h.ext (RingHom.id _)

lemma Regular.map {Q : Pencil m K} (h : Regular Q) {L : Type} [Field L] (a : K →+* L) :
    Regular (castP a Q) :=
  ⟨fun i => (h.symm i).map _, fun b => h.ext (b.comp a)⟩

lemma Regular.tiltP {Q : Pencil m K} (h : Regular Q) (A) : Regular (tilt A Q) :=
  ⟨fun _ => comb_symm h.symm _, fun a => by rw [castP_tilt]; exact (h.ext a).tiltP _⟩

def matrices (f : Eqns (pair m) R) : Pencil m R :=
  fun i => hess (f i)

lemma matrices_map (f : Eqns (pair m) R) (a : R →+* S) :
    matrices (f.map a) = castP a (matrices f) :=
  funext fun _ => hess_map ..

open MvPolynomial

lemma values_matrices (f : Eqns (pair m) R) (x) :
    values (matrices f) x = (2 : R) • fun i => eval x (f i) :=
  funext fun i => hess_dot (f.homog i) x

lemma regular_of_good [EquationTests] {f : Eqns (pair m) K} (hf : f.Good) (h2 : (2:K) ≠ 0) :
    Regular (matrices f) := by
  refine ⟨fun _ => hess_symm _, ?_⟩
  intro L _ a
  rw [← matrices_map]
  intro u hu x hx hk e
  rw [values_matrices, smul_eq_zero] at e
  have h2' : (2:L) ≠ 0 := by simpa only [map_ofNat] using (map_ne_zero a).mpr h2
  have hi := (EquationTests.jac f).mp hf L a x hx (congrFun (e.resolve_left h2'))
  simp_rw [← hess_mul ((f.map a).homog _)] at hi
  refine hu (funext (Fintype.linearIndependent_iff.mp hi u ?_))
  rw [Fin.sum_univ_two]
  rw [comb_vec] at hk
  exact hk

lemma values_ext [CharZero K] {Q Q' : Pencil m K}
    (h : ∀ i, (Q i).IsSymm) (h' : ∀ i, (Q' i).IsSymm) :
    Q = Q' ↔ ∀ x, values Q x = values Q' x :=
  ⟨by rintro rfl; intros; rfl,
    fun e => funext fun i => dot_ext (h i) (h' i) (fun x => congrFun (e x) i)⟩

lemma values_pull (P) (Q : Pencil m R) (x) :
    values (pull P Q) x = values Q (P.val *ᵥ x) :=
  funext fun _ => dot_transform ..

lemma proj_iff [EquationTests] [CharZero K] (hm : 0 < m) {f f' : Eqns (pair m) K}
    (hf : f.Good) (hf' : f'.Good) :
    f.ProjEquiv f' ↔ ∃ P A, pull P (matrices f') = tilt A (matrices f) := by
  unfold Eqns.ProjEquiv
  refine exists_congr fun P => ?_
  rw [EquationTests.lift hm (fun _ _ => rfl) hf hf']
  refine exists_congr fun A => ?_
  rw [values_ext (Q := pull P (matrices f')) (Q' := tilt A (matrices f))
    (fun _ => transform_symm _ (hess_symm _))
    (fun _ => comb_symm (fun _ => hess_symm _) _)]
  refine forall_congr' fun x => ?_
  rw [values_pull, values_tilt, values_matrices, values_matrices, map_smul,
    smul_right_inj (by norm_num : (2:K) ≠ 0), lin_apply, funext_iff]

/-! ## Kernel of a pencil member -/

variable {Q : Pencil m K} {u : Fin 2 → K} {x y : Ind m → K}

lemma Regular.nonisotropic (h : Regular Q) {i : Fin 2} (hu : u i.rev ≠ 0)
    (hx : x ≠ 0) (e : comb Q u *ᵥ x = 0) : x ⬝ᵥ Q i *ᵥ x ≠ 0 := by
  intro he
  apply h.here u (fun a => hu (congrFun a _)) x hx e
  have t := congrArg (x ⬝ᵥ ·) e
  rw [comb_vec, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_zero] at t
  funext j
  change x ⬝ᵥ Q j *ᵥ x = 0
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> fin_cases j <;> try exact he
  · rw [he, smul_zero, zero_add] at t
    exact (mul_eq_zero.mp t).resolve_left hu
  · rw [he, smul_zero, add_zero] at t
    exact (mul_eq_zero.mp t).resolve_left hu

private lemma Regular.cross_aux [IsAlgClosed K] (h : Regular Q) {i : Fin 2} (hu : u i.rev ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0)
    (ex : comb Q u *ᵥ x = 0) (ey : comb Q u *ᵥ y = 0) :
    x ⬝ᵥ Q i *ᵥ y ≠ 0 := by
  intro e
  have a := h.nonisotropic hu hx ex
  have b := h.nonisotropic hu hy ey
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (-(x ⬝ᵥ Q i *ᵥ x) / (y ⬝ᵥ Q i *ᵥ y))
    (show 0 < 2 by decide)
  have hn : x + t • y ≠ 0 := by
    intro hn
    apply a
    conv => lhs; rhs; rhs; rw [eq_neg_of_add_eq_zero_left hn]
    rw [mulVec_neg, mulVec_smul, dotProduct_neg, dotProduct_smul, e, smul_zero, neg_zero]
  apply h.nonisotropic hu hn (by rw [mulVec_add, mulVec_smul, ex, ey, smul_zero, zero_add])
  simp only [dot_expand (h.symm i), mulVec_smul, dotProduct_smul, e, smul_dotProduct, smul_eq_mul]
  linear_combination (eq_div_iff b).mp ht

lemma cast_mulVec (a : R →+* S) (M : Matrix I I R) (x) :
    M.map a *ᵥ (a ∘ x) = a ∘ (M *ᵥ x) :=
  (funext (a.map_mulVec M x)).symm

lemma cast_dot (a : R →+* S) (Q : Pencil m R) (x y) (i) :
    (a ∘ x) ⬝ᵥ castP a Q i *ᵥ (a ∘ y) = a (x ⬝ᵥ Q i *ᵥ y) := by
  rw [castP, cast_mulVec, RingHom.map_dotProduct]

lemma cast_kernel (a : R →+* S) {Q : Pencil m R} {u x} (e : comb Q u *ᵥ x = 0) :
    comb (castP a Q) (a ∘ u) *ᵥ (a ∘ x) = 0 := by
  rw [← map_comb, cast_mulVec, e]
  exact funext fun _ => map_zero _

lemma cast_ne {L : Type} [Field L] (a : K →+* L) {x : Ind m → K} (h : x ≠ 0) :
    a ∘ x ≠ 0 :=
  fun e => h (funext fun i => (map_eq_zero _).mp (congrFun e i))

/-- Kernel line calculation: Jac prevents orthogonality of any two nonzero
vectors in the kernel, by the quadratic argument over an algebraically
closed field. -/
lemma Regular.cross (h : Regular Q) {i : Fin 2} (hu : u i.rev ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0)
    (ex : comb Q u *ᵥ x = 0) (ey : comb Q u *ᵥ y = 0) :
    x ⬝ᵥ Q i *ᵥ y ≠ 0 := by
  let a := algebraMap K (AlgebraicClosure K)
  rw [← map_ne_zero a, ← cast_dot]
  exact (h.map a).cross_aux (u := a ∘ u) ((map_ne_zero a).mpr hu)
    (cast_ne a hx) (cast_ne a hy) (cast_kernel a ex) (cast_kernel a ey)

/-! ## Determinant derivative at roots -/

/-- Cramer's rule: a column at an index k in the support of x can be replaced
by Qᵢ x and this gives a nonsingular matrix, by testing any potential left
kernel vector y against x. -/
lemma Regular.adj (h : Regular Q) {i : Fin 2} (hu : u i.rev ≠ 0)
    (hx : x ≠ 0) (ex : comb Q u *ᵥ x = 0) :
    (comb Q u).adjugate *ᵥ (Q i *ᵥ x) ≠ 0 := by
  rw [← cramer_eq_adjugate_mulVec]
  intro e
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
  obtain ⟨y, hy, t⟩ := exists_vecMul_eq_zero_iff.mpr
    (show ((comb Q u).updateCol k (Q i *ᵥ x)).det = 0
      from congrFun e k)
  have eq (j) := congrFun t j
  simp only [vecMul, updateCol_apply, Pi.zero_apply] at eq
  have z (j) (hne : j ≠ k) : (y ᵥ* comb Q u) j = 0 := by
    simpa only [vecMul, ite_eq_right hne] using eq j

  have ey : comb Q u *ᵥ y = 0 := by
    rw [← (comb_symm h.symm _).eq, mulVec_transpose]
    funext j
    by_cases hj : j ≠ k
    · exact z j hj
    rw [not_ne_iff.mp hj]
    have p : (y ᵥ* comb Q u) ⬝ᵥ x = 0 := by rw [← dotProduct_mulVec, ex, dotProduct_zero]
    rw [dotProduct, Finset.sum_eq_single_of_mem k (Finset.mem_univ _) (fun i _ ne => by
      rw [z _ ne, zero_mul])] at p
    exact (mul_eq_zero.mp p).resolve_right hk
  exact h.cross hu hy hx ey ex (by simpa only [ite_true] using eq k)

variable [Algebra S R] in
private lemma deriv_mul (D : Derivation S R R) (A B : Matrix I I R) :
    (A * B).map D = A * B.map D + A.map D * B := by
  ext
  simp [mul_apply, D.leibniz, Finset.sum_add_distrib, mul_comm]

variable [Algebra S R] in
/-- Differentiate adj(M) M = det M, then specialize and apply to a vector
in the kernel; the term involving derivative of adjugate drops out. -/
lemma Regular.simple (h : Regular Q) {i : Fin 2} (hu : u i.rev ≠ 0)
    (M : Mat m R) (a : R →+* K) (D : Derivation S R R)
    (hm : a.mapMatrix M = comb Q u) (hd : a.mapMatrix (M.map D) = Q i)
    (hz : a M.det = 0) :
    a (D M.det) ≠ 0 := by
  rw [RingHom.map_det, hm] at hz
  obtain ⟨x, hx, ex⟩ := exists_mulVec_eq_zero_iff.mpr hz
  intro g
  have e : a.mapMatrix ((M.adjugate * M).map D) = 0 := by
    rw [adjugate_mul]
    ext j k
    change a (D ((M.det • (1 : Mat m R)) j k)) = 0
    by_cases b : j = k <;> simp [b, g]
  rw [deriv_mul, map_add, _root_.map_mul, _root_.map_mul, RingHom.map_adjugate, hd, hm] at e
  have := congrArg (· *ᵥ x) e
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ex, mulVec_zero, add_zero, zero_mulVec] at this
  exact h.adj hu hx ex this

/-! ## Binary determinant -/

abbrev degree (m : ℕ) : Deg := ⟨m+3, by omega⟩

def universalM (Q : Pencil m R) : Mat m (MvPolynomial (Fin 2) R) :=
  comb (castP C Q) X

lemma universalM_entry (Q : Pencil m R) (i j) :
    universalM Q i j = X 0 * C (Q 0 i j) + X 1 * C (Q 1 i j) := rfl

lemma eval_M (Q : Pencil m R) (u) :
    (eval u).mapMatrix (universalM Q) = comb Q u := by
  ext; simp [universalM_entry, comb]

def binary (Q : Pencil m R) : Form (degree m) 0 R :=
  form (p := (universalM Q).det) (by
    rw [det_apply]
    refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
    change _ ∈ homogeneousSubmodule _ _ _
    apply Submodule.smul_of_tower_mem
    have h (i j) : (universalM Q i j).IsHomogeneous 1 := by
      rw [universalM_entry]
      exact ((isHomogeneous_X _ _).mul (isHomogeneous_C _ _)).add
        ((isHomogeneous_X _ _).mul (isHomogeneous_C _ _))
    rw [mem_homogeneousSubmodule]
    simpa [Ind, degree] using IsHomogeneous.prod Finset.univ _ _ fun i _ => h (σ i) i)

lemma val_binary (Q : Pencil m R) (u) : val (binary Q) u = (comb Q u).det := by
  change eval u (universalM Q).det = _
  rw [RingHom.map_det, eval_M]

lemma map_binary (Q : Pencil m R) (a : R →+* S) :
    (binary Q).map a = binary (castP a Q) := by
  ext1
  change MvPolynomial.map a (universalM Q).det = (universalM _).det
  rw [RingHom.map_det]
  congr 1
  ext i j : 2
  simp [universalM_entry, castP]

lemma exists_rev {u : Fin 2 → K} (h : u ≠ 0) : ∃ i : Fin 2, u i.rev ≠ 0 :=
  have ⟨j, e⟩ := Function.ne_iff.mp h
  ⟨j.rev, by simpa using e⟩

lemma Regular.good [EquationTests] (h : Regular Q) : (binary Q).Good := by
  rw [jac]; intro L _ a x hx
  rw [map_binary]
  intro hz he
  obtain ⟨i, hi⟩ := exists_rev hx
  refine (h.map a).simple hi _ _ (pderiv i) (eval_M ..) ?_ hz (he i)
  ext
  fin_cases i <;> simp [universalM_entry, pderiv_X]

lemma Regular.exists_tilt [Infinite K] [EquationTests] (h : Regular Q) :
    ∃ A, (tilt A Q 0).det ≠ 0 := by
  have aux : ∃ u, val (binary Q) u ≠ 0 := by
    by_contra! H
    have z := ((binary Q).homog 0).eq_zero_of_forall_eval_eq_zero H
    have t := (jac _).mp h.good K (RingHom.id _) 1 one_ne_zero
    rw [Eqns.map_id] at t
    exact t (H _) (by simp [z])
  obtain ⟨v, hv⟩ := aux
  rw [val_binary] at hv
  have hn : v ≠ 0 := by rintro rfl; simp [comb] at hv
  obtain ⟨i, hi⟩ := exists_rev hn
  let M : Matrix (Fin 2) (Fin 2) K := .of ![v, Pi.single i 1]
  refine ⟨GeneralLinearGroup.mkOfDetNeZero M ?_, hv⟩
  rw [det_fin_two]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> simp [M] <;> exact hi

lemma val_tilt (A) (Q : Pencil m R) (x) :
    val (binary (tilt A Q)) x = val (binary Q) (lin _ _ (tr A) x) := by
  rw [val_binary, val_binary, comb_tilt]

def Matches (Q₀ Q : Pencil m K) : Prop :=
  ∀ {L : Type} [Field L] (a : K →+* L) (x : Fin 2 → L),
    (comb (castP a Q₀) x).det = 0 → (comb (castP a Q) x).det = 0

lemma match_of_rel [Infinite K] {Q₀ : Pencil m K}
    (h : Rel (binary Q₀) (binary Q)) (A) :
    ∃ B, Matches (tilt A Q₀) (tilt B Q) := by
  obtain ⟨e, s, -, t⟩ := h
  obtain ⟨M, hm⟩ := (lin _ _).surjective ((lin _ _ (tr A)).trans e)
  have g : binary (tilt (tr M) Q) = s • binary (tilt A Q₀) := by
    ext1 i
    rw [Subsingleton.elim i 0, ← sub_eq_zero]
    apply IsHomogeneous.eq_zero_of_forall_eval_eq_zero
      ((Eqns.homog _ _).sub (Eqns.homog _ _))
    intro x
    rw [map_sub, sub_eq_zero]
    change val _ _ = val _ _
    rw [val_smul, val_tilt, val_tilt, tr_tr, hm]
    exact t _
  refine ⟨tr M, ?_⟩
  intro L _ a x
  rw [← val_binary, ← val_binary, ← map_binary, ← map_binary, g, Eqns.map_smul', val_smul]
  exact fun he => by rw [he, mul_zero]

lemma red_binary {v : FinPlace K} [NumberField K] [EquationTests]
    {M : Pencil m (Op v)} (h : Regular (castP (red v) M))
    {P A} (e : pull P (castP (incl v) M) = tilt A (castP (embed v) Q)) :
    Reduces (binary Q) v := by
  have hd : P.val.det ≠ 0 := (GeneralLinearGroup.det P).ne_zero

  refine ⟨(P.val.det ^ 2)⁻¹, by simp [hd], binary M, EquationTests.of_residue _ ?_,
    (lin _ _ (tr A)).symm, fun x => ?_⟩
  · rw [map_binary]
    exact h.good
  · rw [map_binary, map_binary, val_binary, val_binary, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ hd),
      ← det_transform, ← comb_pull, e, comb_tilt, LinearEquiv.apply_symm_apply]

/-! ## Reduction to pencils with fixed determinant locus -/

section

variable [NumberField K] {v : FinPlace K}

def Peak {L : Type} [NormedField L] (A : GL (Fin 2) L) (c : ℝ) : Prop :=
  (∀ i j, ‖A.val i j‖ ≤ c) ∧ ∃ i j, ‖A.val i j‖ = c

lemma exists_entry (A : GL (Fin 2) R) [Nontrivial R] : ∃ i j, A.val i j ≠ 0 := by
  by_contra! h
  exact Units.ne_zero A (Matrix.ext h)

lemma peak_some {L : Type} [NormedField L] (A : GL (Fin 2) L) :
    ∃ x : L, x ≠ 0 ∧ Peak A ‖x‖ := by
  obtain ⟨i, j, e⟩ := exists_entry A
  obtain ⟨⟨r, s⟩, h⟩ := Finite.exists_max (fun p : Fin 2 × Fin 2 => ‖A.val p.1 p.2‖)
  exact ⟨_, norm_pos_iff.mp ((norm_pos_iff.mpr e).trans_le (h (i, j))),
    fun _ _ => h (_, _), r, s, rfl⟩

lemma peak_global (A : GL (Fin 2) K) :
    ∀ᶠ v in cofinite, Peak (GeneralLinearGroup.map (embed v) A) 1 := by
  obtain ⟨i, j, e⟩ := exists_entry A
  filter_upwards [eventually_all.mpr fun r => eventually_all.mpr fun s =>
    eventual_le (A.val r s), eventual_one e] with v h hv
  exact ⟨h, i, j, hv⟩

/-- Local model, keeping track of the scalar of the coordinate transformation. -/
def Model (Q : Pencil m K) (v : FinPlace K) (c : ℝ) : Prop :=
  ∃ M : Pencil m (Op v), Regular (castP (red v) M) ∧
    ∃ P A, pull P (castP (incl v) M) = tilt A (castP (embed v) Q) ∧ Peak A c

def scales : Rˣ →* GL (Fin 2) R := GeneralLinearGroup.scalar _

lemma val_scales (c : Rˣ) :
    (scales c).val = (c : R) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  change (Matrix.scalar _ (c:R)) = _
  ext
  simp [Matrix.scalar_apply, Matrix.one_apply, Matrix.diagonal_apply]

lemma mapped_scales (a : R →+* S) (c : Rˣ) :
    (GeneralLinearGroup.map a (scales c)).val =
      a c • (1 : Matrix (Fin 2) (Fin 2) S) := by
  change (scales c).val.map a = _
  rw [val_scales]
  ext
  simp [one_apply, apply_ite a]

omit [NumberField K] in
lemma Matches.scaleQ {Q₀} (h : Matches Q₀ Q) (c : Kˣ) :
    Matches Q₀ (tilt (scales c) Q) := by
  intro L _ a x hx
  rw [castP_tilt, comb_tilt_vec, mapped_scales, vecMul_smul, vecMul_one]
  have e : comb (castP a Q) (a c • x) = a c • comb (castP a Q) x := by
    simp [comb, smul_add, smul_smul]
  rw [e, det_smul, h a x hx, mul_zero]

lemma untilt (A : GL (Fin 2) K) (B : GL (Fin 2) (Cp v)) :
    tilt (B * GeneralLinearGroup.map (embed v) (A⁻¹)) (castP (embed v) (tilt A Q)) =
      tilt B (castP (embed v) Q) := by
  rw [castP_tilt, ← tilt_mul, map_inv, inv_mul_cancel_right]

lemma Model.scaleQ (c : Kˣ) (h : Model Q v ‖embed v c‖) :
    Model (tilt (scales c) Q) v 1 := by
  obtain ⟨M, hM, P, A, e, le, i, j, eq⟩ := h
  refine ⟨_, hM, _, _, e.trans (untilt _ _).symm, ?_⟩
  have hp : 0 < ‖embed v c‖ := by simp
  simp only [Peak, Units.val_mul, ← map_inv scales, mapped_scales, Matrix.mul_smul, mul_one,
    Matrix.smul_apply, smul_eq_mul, norm_mul, Units.val_inv_eq_inv_val, map_inv₀, norm_inv]
  exact ⟨fun i j => by rw [inv_mul_le_iff₀ hp, mul_one]; exact le i j,
    i, j, by rw [eq, inv_mul_cancel₀ hp.ne']⟩

variable [EquationTests]

lemma spread_model {f : Eqns (pair m) K} (hf : f.Good) (A) :
    ∀ᶠ v in cofinite, Model (tilt A (matrices f)) v 1 := by
  filter_upwards [spread hf, eventual_nat (show 2 ≠ 0 by decide), peak_global (A⁻¹)]
    with v hv h2 h
  obtain ⟨M, hM, e⟩ := hv
  refine ⟨matrices M, ?_, 1, _, ?_, h⟩
  · rw [← matrices_map]
    exact regular_of_good (hM.map _) (by simpa using h2)
  · rw [castP_tilt, ← tilt_mul, map_inv, inv_mul_cancel, tilt_one, pull_one,
      ← matrices_map, e, matrices_map]

lemma local_models (hm : 0 < m) {f : Eqns (pair m) K} (hf : f.Good)
    (hg : f.GoodReduction v)
    (h2 : (2 : IsLocalRing.ResidueField (Op v)) ≠ 0) :
    Reduces (binary (matrices f)) v ∧
    ∀ A, ∃ x : Cp v, x ≠ 0 ∧ Model (tilt A (matrices f)) v ‖x‖ := by
  obtain ⟨F, hF, g⟩ := hg
  obtain ⟨P, B, e⟩ := (proj_iff hm (hf.map _) (hF.map _)).mp g
  rw [matrices_map, matrices_map] at e
  have h : Regular (castP (red v) (matrices F)) := by
    rw [← matrices_map]
    exact regular_of_good (hF.map _) h2
  refine ⟨red_binary h e, fun A => ?_⟩
  obtain ⟨x, ne, hx⟩ := peak_some (B * GeneralLinearGroup.map (embed v) A⁻¹)
  exact ⟨x, ne, _, h, P, _, e.trans (untilt _ _).symm, hx⟩

def FixedCase (m : ℕ) (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (Q₀ : Pencil m K), Regular Q₀ → (Q₀ 0).det ≠ 0 →
    ∀ (Q : ℕ → Pencil m K), (∀ n, Regular (Q n)) → (∀ n, Matches Q₀ (Q n)) →
      (∀ᶠ v in cofinite, ∀ n, Model (Q n) v 1) →
        Stable (fun i j => ∃ P, pull P (Q j) = Q i)

lemma proj_of_pull (hm : 0 < m) {f f' : Eqns (pair m) K} (hf : f.Good) (hf' : f'.Good)
    {A A' P} (e : pull P (tilt A' (matrices f')) = tilt A (matrices f)) :
    f.ProjEquiv f' := by
  refine (proj_iff hm hf hf').mpr ⟨P, A'⁻¹ * A, ?_⟩
  rw [tilt_mul, ← e, tilt_pull, ← tilt_mul, inv_mul_cancel, tilt_one]

/-- First stabilize the binary determinant, then normalize local scalars. -/
lemma of_fixed (hm : 0 < m) (hn : NonExceptional K) (h : FixedCase m K) :
    (pair m).Shafarevich K := by
  rw [shaf_iff]
  intro f hf hg
  have hr n := regular_of_good (hf n) (by norm_num)
  have hl := (hg.and (eventual_nat (show 2 ≠ 0 by decide))).mono fun v hv n =>
    local_models hm (hf n) (hv.1 n) (by simpa using hv.2)
  obtain ⟨φ, d, t⟩ := hyp_fin hn (d := degree m) (by simp)
    _ (fun n => (hr n).good) (hl.mono fun v hv n => (hv n).1)
  apply Stable.sub d
  obtain ⟨A, hA⟩ := (hr (φ 0)).exists_tilt
  choose B g using fun n => match_of_rel (t 0 n) A
  let Q n := tilt (B n) (matrices (f (φ n)))
  obtain ⟨c, hc⟩ := scale (fun n v x => Model (Q n) v ‖x‖)
    (hl.mono fun v hv n => (hv _).2 _)
    (fun n => by simpa only [norm_one] using spread_model (hf (φ n)) (B n))

  have lt : ∀ᶠ v in cofinite, ∀ n, Model (tilt (scales (c n)) (Q n)) v 1 :=
    hc.mono fun v hv n =>
      have ⟨_, h', e⟩ := hv n
      Model.scaleQ _ (e ▸ h')
  apply (h _ ((hr _).tiltP _) hA _
    (fun n => ((hr _).tiltP _).tiltP _) (fun n => Matches.scaleQ (g n) _) lt).mono
  rintro i j ⟨P, e⟩
  rw [← tilt_mul, ← tilt_mul] at e
  exact proj_of_pull hm (hf _) (hf _) e

end

end Pair

end OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Ex
