module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactSync

/-!
# An elementary modification

Move a residual eigenvalue up by one. We work along an idempotent
cutting out a residual eigen-quotient. The map from new to old
coordinates is `1-E+X E`.
-/

@[expose] public section
noncomputable section

open Matrix Polynomial Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open Curves RH


open Groups

local notation "qc" => algebraMap ℚ ℂ
local notation "ic" => algebraMap ℤ ℂ
local notation "iq" => algebraMap ℤ ℚ
local notation "cp" => Polynomial.C (R := ℚ)

variable {B : L.Base} {m : Type} [Fintype m] [DecidableEq m]

lemma Horizontal.inv {N N' : Potential B m} {T : GL m B.line.R}
    (h : Horizontal N N' T.val) : Horizontal N' N T⁻¹.val := by
  intro r
  let U (r : Route B) := GeneralLinearGroup.map r.evR T
  have t := deriv_GL_inv (fun w => U (r.near w))
    (D := (U r).val * N r - N' r * (U r).val) (h r)
  rw [r.near_self, Matrix.mul_sub, gl_inv_mul_cancel_left, Matrix.sub_mul,
    Matrix.mul_assoc, gl_mul_inv_cancel_right, neg_sub] at t
  exact t

section Matrices
variable {R S : Type*} [CommRing R] [CommRing S]

/-- Multiply one summand by a scalar. -/
def tailor (E : Matrix m m R) (x : R) : Matrix m m R :=
  1 - E + x • E

variable {E : Matrix m m R}

lemma tailor_E (h : IsIdempotentElem E) (x : R) :
    tailor E x * E = x • E := by
  rw [tailor, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, h.eq,
    sub_self, zero_add]

lemma E_tailor (h : IsIdempotentElem E) (x : R) :
    E * tailor E x = x • E := by
  rw [tailor, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, h.eq,
    sub_self, zero_add]

lemma tailor_Q (h : IsIdempotentElem E) (x : R) :
    tailor E x * (1 - E) = 1 - E := by
  rw [Matrix.mul_sub, Matrix.mul_one, tailor_E h, tailor, add_sub_cancel_right]

lemma tailor_unit (h : IsIdempotentElem E) {x y : R} (e : x * y = 1) :
    tailor E x * tailor E y = 1 := by
  rw [show tailor E y = _ + _ from rfl, Matrix.mul_add, tailor_Q h, Matrix.mul_smul, tailor_E h, smul_smul,
    mul_comm y, e, one_smul, sub_add_cancel]

omit [Fintype m] [DecidableEq m] in
lemma cast_smul {n : Type} (f : R →+* S) (x : R) (M : Matrix n m R) :
    (x • M).map f = f x • M.map f :=
  Matrix.ext fun _ _ => map_mul f _ _

omit [Fintype m] in
lemma cast_tailor (f : R →+* S) (x : R) :
    (tailor E x).map f = tailor (E.map f) (f x) := by
  simp [tailor, Matrix.map_add, Matrix.map_sub, cast_smul]

end Matrices

omit [Fintype m] [DecidableEq m] in
lemma divide_by_X (M : Matrix m m ℚ[X]) (h : M.map (evalRingHom 0) = 0) :
    ∃ K, M = (X : ℚ[X]) • K := by
  have d (i j) : X ∣ M i j :=
    X_dvd_iff.mpr (by
      rw [coeff_zero_eq_eval_zero]
      exact congrArg (fun A => A i j) h)
  choose K hK using d
  exact ⟨of K,Matrix.ext hK⟩

variable {E : Matrix m m ℚ} {μ : ℚ} {N : Matrix m m ℚ[X]}

lemma shift_poly (B : L.Base)
    (h : IsIdempotentElem E) (he : E * cuspRes N = μ • E) :
    ∃ M : Matrix m m ℚ[X],
      (tailor (E.map cp) X * M =
        N * tailor (E.map cp) X + B.line.d • E.map cp) ∧
      (1 - E) * cuspRes M = cuspRes N * (1 - E) ∧
      cuspRes M * E = (μ + 1) • E := by
  let P := E.map cp
  have hp : IsIdempotentElem P := h.map (cp).mapMatrix
  obtain ⟨K,hk⟩ := divide_by_X (P * N - cp μ • P) (by
    dsimp only [P]
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, cast_smul, qcast_zero,
      show (evalRingHom 0) (cp μ) = μ from eval_C]
    exact sub_eq_zero.mpr he)
  let L := (1 - P) * N + P * K
  have hl : tailor P X * L = N - cp μ • P := by
    dsimp only [L]
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc _ _ K,
      tailor_Q hp, tailor_E hp, Matrix.smul_mul, ← Matrix.mul_smul, ← hk, Matrix.mul_sub,
      ← Matrix.mul_assoc, Matrix.mul_smul, hp.eq, Matrix.sub_mul, Matrix.one_mul]
    abel
  let M := L * tailor P X + (cp μ + B.tailPoly) • P
  have hm : tailor P X * M = N * tailor P X + B.line.d • P := by
    dsimp only [M]
    rw [Matrix.mul_add, ← Matrix.mul_assoc, hl, Matrix.sub_mul, Matrix.smul_mul,
      E_tailor hp, Matrix.mul_smul, tailor_E hp, add_smul, ← add_assoc, sub_add_cancel,
      smul_smul, B.d_eq_tail, mul_comm]
  refine ⟨M,hm,?_,?_⟩
  · have t := congrArg (fun A => A.map (evalRingHom 0)) hm
    dsimp only [P] at t
    generalize M = M' at t ⊢
    rw [Matrix.map_mul, Matrix.map_add _ (map_add _), Matrix.map_mul, cast_tailor,
      cast_smul, qcast_zero] at t
    simpa [B.d_eq_tail, tailor, cuspRes] using t
  · dsimp only [M, P, cuspRes]
    rw [Matrix.map_add _ (map_add _), Matrix.map_mul, cast_tailor, cast_smul, qcast_zero,
      Matrix.add_mul, Matrix.mul_assoc, tailor_E h, Matrix.smul_mul, h.eq]
    simp [B.tailPoly_zero]

open scoped Matrix.Norms.Operator in
theorem modification (B : L.Base) (h : IsIdempotentElem E)
    (he : E * cuspRes N = μ • E) :
    ∃ (M : Matrix m m ℚ[X]) (T : GL m B.line.R),
      Horizontal (finiteConn B N) (finiteConn B M) T.val ∧
      (∀ r : Route B, T.val.map r.evR = tailor (E.map qc) r.z⁻¹) ∧
      (∀ r : Route B, T⁻¹.val.map r.evR = tailor (E.map qc) r.z) ∧
      (1 - E) * cuspRes M = cuspRes N * (1 - E) ∧
      cuspRes M * E = (μ + 1) • E := by
  obtain ⟨M,hm,g⟩ := shift_poly B h he
  let P := E.map (algebraMap ℚ B.line.R)
  have hp : IsIdempotentElem P := h.map (algebraMap ℚ B.line.R).mapMatrix
  let x := B.t_unit.unit
  let T : GL m B.line.R := ⟨tailor P x.val, tailor P x⁻¹.val,
    tailor_unit hp x.mul_inv, tailor_unit hp x.inv_mul⟩
  have t (r : Route B) : T.val.map r.evR = tailor (E.map qc) r.z := by
    change (tailor (E.map _) B.line.t).map _ = _
    rw [cast_tailor, qcast, r.evR_t]
  have ti (r : Route B) : T⁻¹.val.map r.evR = tailor (E.map qc) r.z⁻¹ := by
    change (tailor (E.map _) x⁻¹.val).map _ = _
    rw [cast_tailor, qcast, ← r.evR_t]
    congr 1
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, show x⁻¹.val * B.line.t = 1 from x.inv_mul, map_one]
  refine ⟨M,T⁻¹,Horizontal.inv ?_,ti,t,g⟩
  intro r
  have d : HasDerivAt (fun w => tailor (E.map qc) w) (E.map qc) r.z := by
    simpa only [one_smul] using! ((hasDerivAt_id' r.z).smul_const
      (E.map qc)).const_add (1 - E.map qc)
  have e := congrArg (fun A => A.map r.ev) hm
  rw [Matrix.map_mul, Matrix.map_add _ (map_add _), Matrix.map_mul, cast_tailor,
    cast_smul, qcast, r.ev_X] at e
  change HasDerivAt _
    (T.val.map r.evR * ((r.ev B.line.d)⁻¹ • M.map r.ev) -
      ((r.ev B.line.d)⁻¹ • N.map r.ev) * T.val.map r.evR) _
  rw [t, Matrix.mul_smul, Matrix.smul_mul, e, smul_add, inv_smul_smul₀ r.d_ne, add_sub_cancel_left]
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [r.eventually_z_near] with w hw
  simp only [t, hw]

end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
