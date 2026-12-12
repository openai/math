module

public import OAI.NumberTheory.Transcendence.Schanuel.Holonomy.Transport
public import OAI.Algebra.PowerSeries.Derivation

/-!
# Formal transport and the connection

Along a straight formal arc, differentiating in the arc variable gives
the horizontal equation by formal iterated integration. Now let an
absolute derivation act on the coefficients (both basepoint and slope
can move). The discrepancy of horizontal compatibility for that
derivation is a solution of the original ODE with zero constant
coefficient: here one uses the integrability of the connection.
We work at the level of an individual endpoint, then assemble.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Holonomy

open Curves Matrix MatrixApprox

open PowerSeries OAI.Algebra.PowerSeries

variable (p : Pole) {n : ℕ}

section alg

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
variable (D : Derivation k R R)

def wsp : Words R n →+ Words R n where
  toFun f := Series.of (D ∘ f)
  map_zero' := by
    ext w hw
    simp [Series.of_apply _ hw]
  map_add' _ _ := by
    ext w hw
    simp [Series.of_apply _ hw]

variable (f g : Words R n)

lemma wsp_apply (l) : wsp D f l = D (f l) := by
  by_cases h : (Bound.fin n).Allows l.length
  · exact Series.of_apply (D ∘ f) h
  · rw [Series.apply_long _ h, Series.apply_long _ h, map_zero]

lemma wsp_one : wsp D (1 : Words R n) = 0 := by
  ext l; simp [wsp_apply, apply_ite D]

lemma wsp_mul :
    wsp D (f*g) = wsp D f * g + f * wsp D g := by
  ext l hl
  simp only [Series.add_apply, wsp_apply, Series.mul_apply _ _ hl, map_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by rw [D.leibniz]; simp; ring

lemma wsp_W (w) : wsp D (Series.W w : Words R n) = 0 := by
  ext l; simp [wsp_apply, apply_ite D]

lemma wsp_letters (c : Bool → R) :
    wsp D (letters n c) = letters n (D ∘ c) := by
  ext l
  simp [wsp_apply, letters, apply_ite D]

lemma wsp_leftMatrix :
    (Series.leftMatrix f).map D = Series.leftMatrix (wsp D f) := by
  ext w v
  rw [Matrix.map_apply, Series.leftMatrix_apply, Series.leftMatrix_apply,
    ← wsp_apply, wsp_mul, wsp_W, mul_zero, add_zero]

lemma wsp_rightMatrix :
    (rightMatrix f).map D = rightMatrix (wsp D f) := by
  ext w v
  rw [Matrix.map_apply, rightMatrix_apply, rightMatrix_apply, ← wsp_apply, wsp_mul, wsp_W,
    zero_mul, zero_add]

lemma dmat_mul {μ ν σ : Type*} [Fintype ν]
    (A : Matrix μ ν R) (B : Matrix ν σ R) :
    (A * B).map D = (A.map D) * B + A * (B.map D) := by
  ext
  simp [mul_apply, D.leibniz, Finset.sum_add_distrib, add_comm, mul_comm]

lemma wsp_inv {F : Ones R n} {a b}
    (h : wsp D F.val = a * F.val - F.val * b) :
    wsp D (F⁻¹).val = b * (F⁻¹).val - (F⁻¹).val * a := by
  have left : (F⁻¹).val * F.val = 1 := congrArg Subtype.val (inv_mul_cancel F)
  have zero := wsp_mul D (F⁻¹).val F.val
  rw [left, wsp_one, h, mul_sub, ← mul_assoc, ← mul_assoc _ F.val, left, one_mul] at zero
  apply (Series.isUnit_of_aug_one F.property).mul_left_inj.mp
  rw [sub_mul, mul_assoc, left, mul_one]
  rw [← add_sub_assoc] at zero
  exact eq_sub_of_add_eq (sub_eq_zero.mp zero.symm)

lemma dmat_switch {F G : Ones R n} {a b u v}
    (hF : wsp D F.val = a * F.val - F.val * u)
    (hG : wsp D G.val = b * G.val - G.val * v) :
    (switch (F,G)).val.map D =
      (Series.leftMatrix b - rightMatrix a) * (switch (F,G)).val -
      (switch (F,G)).val * (Series.leftMatrix v - rightMatrix u) := by
  simp only [switch_val, dmat_mul, wsp_leftMatrix, wsp_rightMatrix, wsp_inv D hF, hG,
    map_sub, map_mul, rightMatrix_mul, sub_mul, mul_sub, mul_assoc]
  rw [(leftMatrix_comm v _).eq, (leftMatrix_comm G.val a).symm.left_comm]
  abel

variable {ι μ : Type*} [DecidableEq ι]

/-- Product rule, adapting the proof in JetBound. -/
lemma dprod (s : Finset ι) (r : ι → R) :
    D (∏ i ∈ s, r i) = ∑ i ∈ s, D (r i) * ∏ j ∈ s.erase i, r j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, D.leibniz, add_comm, Finset.sum_insert hi,
      Finset.erase_insert hi, smul_eq_mul, mul_comm, ih, smul_eq_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hj hi).symm,
      Finset.prod_insert (fun h => hi (Finset.mem_of_mem_erase h)),
      mul_left_comm]

variable [Fintype ι] [Fintype μ] [DecidableEq μ]

lemma dmat_kron {A M N : ι → Matrix μ μ R}
    (h : ∀ i, (A i).map D = M i * A i - A i * N i) :
    (piKronecker A).map D =
      (∑ i, TPower.slot i (M i)) * piKronecker A -
      piKronecker A * (∑ i, TPower.slot i (N i)) := by
  ext w v
  rw [Matrix.map_apply, piKronecker_apply, dprod, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have aux B : piKronecker (Function.update A i B) w v =
      B (w i) (v i) * ∏ j ∈ Finset.univ.erase i, A j (w j) (v j) := by
    rw [piKronecker_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  change ((A i).map D) (w i) (v i) * _ = _
  rw [slot_kron, kron_slot, Matrix.sub_apply, aux, aux, h i, Matrix.sub_apply, sub_mul]

end alg

section curl
variable (n)
variable {R : Type*} [CommRing R] [Algebra ℚ R]
variable (x : R)

lemma commute_form (a b : R) :
    Commute (letters n (form p x a)) (letters n (form p x b)) := by
  rw [← mul_one a, ← mul_one b, form_smul, form_smul, letters_smul, letters_smul]
  exact ((Commute.refl _).smul_left _).smul_right _

variable (D E : Derivation ℚ R R)

lemma curl_form (hx : Clear p x) (he : Function.Commute D E) :
    wsp D (letters n (form p x (E x))) =
      wsp E (letters n (form p x (D x))) := by
  rw [wsp_letters, wsp_letters]
  congr 1
  ext b
  have aux (D : Derivation ℚ R R) (a : R) :
      (x - algebraMap ℚ R (p.emb b)) * D (form p x a b) =
        D a - a * D x * Ring.inverse (x - algebraMap ℚ R (p.emb b)) := by
    have t := D.leibniz (x - algebraMap ℚ R (p.emb b)) (form p x a b)
    rw [form, mul_left_comm, Ring.mul_inverse_cancel _ (hx _), mul_one,
      map_sub, D.map_algebraMap, sub_zero, smul_eq_mul, smul_eq_mul] at t
    rw [t]
    unfold form; ring
  apply (hx b).mul_right_inj.mp
  rw [Function.comp_apply, Function.comp_apply, aux, aux, he x,
    mul_comm (E x) (D x)]

end curl

variable {K : Type*} [Field K] [Algebra ℚ K]

section
omit [Algebra ℚ K] in
lemma flat_iff (c) (H : Words K⟦X⟧ n) :
    FormalHol.Flat c H ↔
      wsp (derivative (R := K)) H = letters n c * H := by
  constructor
  · intro h
    ext l hl
    rw [wsp_apply]
    cases l with
    | nil => simp [h.deriv_nil, letters_nil]
    | cons => rw [h.deriv_cons _ _ hl, letters_mul_cons _ _ _ _ hl]
  · intro h
    constructor
    · rw [← wsp_apply, h]; simp [letters_nil]
    intro b l hl
    rw [← wsp_apply, h, letters_mul_cons _ _ _ _ hl]

variable (n)
variable (x a : K)

lemma derivative_blade :
    wsp (derivative (R := K)) (blade p n x a).val =
      letters n (form p (line x a) (C a)) * (blade p n x a).val := by
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  exact (flat_iff ..).mp (FormalHol.flat_frame _)

variable (D : Derivation ℚ K K)

lemma coeffDeriv_transport (hx : Safe p x) :
    wsp (coeffDeriv D) (blade p n x a).val =
      letters n (form p (line x a) (coeffDeriv D (line x a))) * (blade p n x a).val -
      (blade p n x a).val * letters n (form p (C x) (C (D x))) := by
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  let H := (blade p n x a).val
  let L := letters n (form p (line x a) (coeffDeriv D (line x a)))
  let c := form p (line x a) (C a)
  have curl : wsp (derivative (R := K)) L = wsp (coeffDeriv D) (letters n c) := by
    have h := curl_form p n (line x a) ((derivative (R := K)).restrictScalars ℚ) (coeffDeriv D)
      (clear_line _ _ _ hx) (derivative_coeffDeriv D)
    change wsp (derivative (R := K)) L = wsp (coeffDeriv D)
      (letters n (form p (line x a) (derivative (R := K) (line x a)))) at h
    rw [derivative_line] at h
    exact h
  have flat : FormalHol.Flat c (wsp (coeffDeriv D) H - L * H) := by
    rw [flat_iff, map_sub, wsp_mul]
    have e : wsp (derivative (R := K)) (wsp (coeffDeriv D) H) =
        wsp (coeffDeriv D) (wsp (derivative (R := K)) H) := by ext; simp [wsp_apply, derivative_coeffDeriv]
    have hd : wsp (derivative (R := K)) H = letters n c * H := derivative_blade ..
    have cd : Commute L (letters n c) := commute_form _ _ _ _ _
    rw [e, hd, wsp_mul, curl, mul_sub, cd.left_comm]
    abel
  have l0 : Series.map constantCoeff L = letters n (form p x (D x)) := by
    unfold L
    rw [letters_map, map_form _ _ _ _ (clear_line _ _ _ hx),
      constantCoeff_coeffDeriv, constantCoeff_line]
  have h0 : Series.map constantCoeff H = 1 :=
    congrArg Subtype.val (constant_blade ..)
  have d0 : Series.map constantCoeff (wsp (coeffDeriv D) H) = 0 := by
    rw [show Series.map constantCoeff (wsp (coeffDeriv D) H) =
          wsp D (Series.map constantCoeff H) by ext; simp [wsp_apply, constantCoeff_coeffDeriv],
      h0, wsp_one]
  have t := flat.factor
  rw [map_sub, d0, map_mul, h0, mul_one, zero_sub, l0, map_neg, letters_map,
    map_form _ _ _ _ ((clear_iff _ _).mpr hx), mul_neg] at t
  rw [sub_eq_iff_eq_add, add_comm, ← sub_eq_add_neg] at t
  exact t

end

variable (n) {ι : Type} [Fintype ι] [DecidableEq ι]
variable (z c : Coord ι → K)

lemma derivative_drive1 (x y a b : K) :
    (drive1 p n x y a b).val.map (derivative (R := K)) =
      omega1 p n (line x a) (line y b) (C a) (C b) * (drive1 p n x y a b).val := by
  unfold omega1 drive1
  have h (x a : K) :
      wsp (derivative (R := K)) (blade p n x a).val =
        letters n (form p (line x a) (C a)) * (blade p n x a).val - (blade p n x a).val * 0 := by
    rw [derivative_blade, mul_zero, sub_zero]
  rw [dmat_switch _ (h x a) (h y b), map_zero, map_zero, sub_zero, mul_zero, sub_zero]

lemma derivative_drive :
    (drive p n z c).val.map (derivative (R := K)) =
      omega p n (lines z c) (C ∘ c) * (drive p n z c).val := by
  rw [← sub_zero (_ * _), ← mul_zero (drive p n z c).val]
  have e : (0 : Matrix (Ix n ι) (Ix n ι) K⟦X⟧) = ∑ i, TPower.slot i 0 := by simp
  rw [e, drive, tensorFamily_val, omega]
  apply dmat_kron
  intro i
  rw [derivative_drive1, mul_zero, sub_zero]
  rfl

lemma coeffDeriv_tensor (D : Derivation ℚ K K) (hz : ∀ i, Safe p (z i)) :
    (drive p n z c).val.map (coeffDeriv D) =
      omega p n (lines z c) (coeffDeriv D ∘ lines z c) * (drive p n z c).val -
      (drive p n z c).val * (omega p n z (D ∘ z)).map C := by
  rw [map_omega _ _ _ _ _ (fun i => (clear_iff ..).mpr (hz i)), drive, tensorFamily_val,
    omega, omega]
  apply dmat_kron
  intro i
  exact dmat_switch _
    (coeffDeriv_transport p n _ (c (i,false)) D (hz (i,false)))
    (coeffDeriv_transport p n _ (c (i,true)) D (hz (i,true)))

lemma drive_factor (G : Matrix (Ix n ι) (Ix n ι) K⟦X⟧)
    (h : G.map (derivative (R := K)) = omega p n (lines z c) (C ∘ c) * G) :
    G = (drive p n z c).val * (G.map constantCoeff).map C := by
  let B := drive p n z c
  let H := (B⁻¹).val * G
  have e : B.val * H = G := B.mul_inv_cancel_left G
  have d : H.map (derivative (R := K)) = 0 := by
    apply B.isUnit.mul_right_inj.mp
    apply add_left_cancel (a := B.val.map (derivative (R := K)) * H)
    rw [← dmat_mul, e, h, mul_zero, add_zero,
      show B.val.map _ = _ from derivative_drive p n z c, mul_assoc, e]
  have h0 : G.map constantCoeff = H.map constantCoeff := by
    have b0 : B.val.map constantCoeff = 1 := congrArg Units.val (constant_drive p n z c)
    rw [← e, Matrix.map_mul, b0, one_mul]
  rw [h0]
  refine e.symm.trans (congrArg _ ?_)
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  apply Matrix.ext
  intro i j
  rw [Matrix.map_apply, Matrix.map_apply]
  apply derivative.ext
  · rw [derivative_C]
    exact congrFun (congrFun d i) j
  · simp

end OAI.NumberTheory.Transcendence.Schanuel.Holonomy
