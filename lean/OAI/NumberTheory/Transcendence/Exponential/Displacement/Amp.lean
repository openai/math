module
public import Mathlib.Analysis.Complex.Exponential
public import OAI.NumberTheory.Transcendence.Exponential.Lens.Basic
public import OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness
public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Basic
import OAI.NumberTheory.Transcendence.Shared.PolyAction.Bounds
import OAI.NumberTheory.Transcendence.Shared.PolyAction.Span

/-!
# Integral carrier amplification

Let `z` be the displacement variables. Replacing its block by right translation
by `N/d` acts on monomials through degree J. After clearing `d ^ J` the coefficients
are polynomial in N, d. Using a polynomial lens for N, d, we get polynomials on
an auxiliary (vertex) coordinate space and hence matrices pairing two different
monomial representations. These are the integral carrier matrices of the seed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Displacement.Amp

open Matrix Lens PolyAction
open scoped Kronecker

variable {ι ν R S : Type} [CommRing R] [CommRing S] {J : ℕ}

section signature

variable [Fintype ι]

def input (P : Pair ι R) (z : Coord ι ν → R) : Coord ι ν → R :=
  glueCoords (block z * P.N) (P.d • (z ∘ Sum.inr))

def signature (P : Pair ι R) (z : Coord ι ν → R) (m : Mon (Coord ι ν) J) : R :=
  P.d ^ (J - m.val.degree) * evalVec J (input P z) m

lemma map_signature (f : R →+* S) (P : Pair ι R) (z : Coord ι ν → R)
    (m : Mon (Coord ι ν) J) :
    f (signature P z m) = signature (P.map f) (f ∘ z) m := by
  have h : f ∘ input P z = input (P.map f) (f ∘ z) := by
    apply coord_ext
    · exact Matrix.map_mul
    · intro; exact _root_.map_mul _ _ _
  rw [signature, signature, _root_.map_mul, _root_.map_pow, map_evalVec, ← h]; rfl

lemma signature_along [DecidableEq ι] {P Q : Pair ι R} {g : GL ι R} {c : R}
    (h : Along g c P Q) (z : Coord ι ν → R) (m : Mon (Coord ι ν) J) :
    signature Q z m = c ^ J * signature P (translate z g.val) m := by
  have : input Q z = c • input P (translate z g.val) := by
    apply coord_ext
    · change block z * Q.N = c • (block z * g.val * P.N)
      rw [h.N, Matrix.mul_smul, Matrix.mul_assoc]
    · intro j
      change Q.d * _ = c * (P.d * _)
      rw [h.d, mul_assoc]; rfl
  rw [signature, signature, h.d, this, mul_pow, evalVec_smul, mul_mul_mul_comm,
    ← pow_add, Nat.sub_add_cancel m.2]

lemma signature_focus [DecidableEq ι] {P : Pair ι R} (h : Focused P) (z : Coord ι ν → R)
    (m : Mon (Coord ι ν) J) :
    signature P z m = P.d ^ J * evalVec J z m := by
  have : input P z = P.d • z := by
    refine coord_ext ?_ (fun _ => rfl)
    change block z * P.N = P.d • block z
    rw [h.N, Matrix.mul_smul, Matrix.mul_one]
  rw [signature, this, evalVec_smul, ← mul_assoc, ← pow_add, Nat.sub_add_cancel m.2]

end signature

variable [DecidableEq ι] [DecidableEq ν]

variable (ν) in
def shape (P : Pair ι R) : Matrix (Coord ι ν) (Coord ι ν) R :=
  fromBlocks (1 ⊗ₖ P.Nᵀ) 0 0 (P.d • (1 : Matrix ν ν R))

lemma map_shape (f : R →+* S) (P : Pair ι R) : (shape ν P).map f = shape ν (P.map f) := by
  ext (_|_) (_|_) <;> simp [shape, one_apply, apply_ite f]

variable [Fintype ι] [Fintype ν]

lemma shape_mulVec (P : Pair ι R) (z : Coord ι ν → R) :
    shape ν P *ᵥ z = input P z := by
  ext (⟨i, j⟩|i)
  · simp [shape, mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      one_apply, ite_mul, input, block, mul_apply, mul_comm]
  · simp [shape, mulVec, dotProduct, one_apply, ite_mul, input]

def row (P : Pair ι R) (m : Mon (Coord ι ν) J) : Mon (Coord ι ν) J → R :=
  P.d ^ (J - m.val.degree) • affMat J (shape ν P) 0 m

lemma dot_row (P : Pair ι R) (m : Mon (Coord ι ν) J) (z : Coord ι ν → R) :
    evalVec J z ⬝ᵥ row P m = signature P z m := by
  rw [row, dotProduct_comm, smul_dotProduct]
  change _ * (affMat J (shape ν P) 0 *ᵥ evalVec J z) m = _
  rw [affMat_mulVec_evalVec_linear, shape_mulVec]
  rfl

lemma map_row (f : R →+* S) (P : Pair ι R) (m n : Mon (Coord ι ν) J) :
    f (row P m n) = row (P.map f) m n := by
  have : f (affMat J (shape ν P) 0 m n) = affMat J (shape ν (P.map f)) 0 m n := by
    rw [← map_shape, ← map_affMat_linear]
    rfl
  rw [row, Pi.smul_apply, smul_eq_mul, _root_.map_mul, _root_.map_pow, this]
  rfl

variable {κ : Type} (B : Pair ι (MvPolynomial κ ℤ))

variable (ν) in
def factor : ℕ :=
  B.d.totalDegree + Finset.univ.sup (fun i => Finset.univ.sup
    (fun j => (shape ν B i j).totalDegree))

variable (ν) in
def order (J : ℕ) : ℕ := J * factor ν B

def carrier (m : Mon (Coord ι ν) J) :
    Matrix (Mon (Coord ι ν) J) (Mon κ (order ν B J)) ℤ :=
  of (fun n => coeffVec _ (row B m n))

lemma degree_row (m n : Mon (Coord ι ν) J) : (row B m n).totalDegree ≤ order ν B J := by
  rw [order, factor, mul_add]
  refine (MvPolynomial.totalDegree_mul ..).trans (Nat.add_le_add
    ((MvPolynomial.totalDegree_pow ..).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
    (totalDegree_affMat_le ?_ (by simp) _ _))
  intro i j
  exact Finset.le_sup_of_le (Finset.mem_univ i)
    (Finset.le_sup_of_le (Finset.mem_univ j) le_rfl)

variable [Fintype κ]

lemma carrier_mulVec (m : Mon (Coord ι ν) J) (w : κ → R) :
    (carrier B m).map (Int.castRingHom R) *ᵥ evalVec (order ν B J) w =
      row (B.map (beval w)) m := by
  funext n
  rw [← map_row]
  exact map_coeffVec_dotProduct (Int.castRingHom R) w (degree_row B m n)

/-- Extend diagonally to many lanes. -/
def lift {α : Type} [DecidableEq α] (j : α × Mon (Coord ι ν) J) :
    Matrix (α × Mon (Coord ι ν) J) (Mon κ (order ν B J)) ℤ :=
  of (fun i n => if i.1 = j.1 then carrier B j.2 i.2 n else 0)

variable {α : Type} [DecidableEq α]

omit [Fintype κ] in
lemma lift_vecMul [Fintype α] (j : α × Mon (Coord ι ν) J)
    (v : α × Mon (Coord ι ν) J → R) :
    v ᵥ* (lift B j).map (Int.castRingHom R) =
      (fun i => v (j.1, i)) ᵥ* (carrier B j.2).map (Int.castRingHom R) := by
  funext n
  simp [lift, vecMul, dotProduct, Fintype.sum_prod_type, apply_ite Int.cast,
    mul_ite]

variable (ν) in
omit [Fintype κ] in
open scoped MvPolynomialNorm in
lemma lift_bound : ∃ C : ℕ, ∀ {α : Type} [DecidableEq α] {J : ℕ}
    (j i : α × Mon (Coord ι ν) J) (n),
      |(lift B j i n : ℝ)| ≤ Real.exp (J * (C : ℝ)) := by
  obtain ⟨r, hr⟩ := (Set.finite_range
    (fun ij : Coord ι ν × Coord ι ν => ‖shape ν B ij.1 ij.2‖)).bddAbove
  let D := max 1 (max ‖B.d‖ r)
  have hD : 1 ≤ D := le_max_left ..
  have hD' : 0 ≤ D := zero_le_one.trans hD
  have hd : ‖B.d‖ ≤ D := le_max_of_le_right (le_max_left ..)
  have hshape (i j) : ‖shape ν B i j‖ ≤ D :=
    (hr (Set.mem_range.mpr ⟨(i, j), rfl⟩)).trans (le_max_of_le_right (le_max_right ..))
  obtain ⟨C, hC⟩ := exists_nat_gt (D * ((Fintype.card (Coord ι ν) + 1 : ℝ) * D))
  use C
  intro α _ J j i n
  rw [lift, of_apply]
  split
  case isFalse => simpa using Real.exp_nonneg _
  rw [← Int.norm_eq_abs, Real.exp_nat_mul]
  refine (MvPolynomial.norm_coeff_le _ _).trans ?_
  rw [row, Pi.smul_apply, smul_eq_mul]
  refine (norm_mul_le ..).trans ?_
  refine (mul_le_mul ?_ (norm_affMat_le hD hshape (by simp [hD']) _ _)
    (norm_nonneg _) (pow_nonneg hD' J)).trans ?_
  · exact (norm_pow_le ..).trans ((pow_le_pow_left₀ (norm_nonneg _) hd _).trans
      (pow_le_pow_right₀ hD (Nat.sub_le ..)))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (hC.le.trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))) _

lemma carrier_signature (m : Mon (Coord ι ν) J) (z : Coord ι ν → R) (w : κ → R) :
    (evalVec J z ᵥ* (carrier B m).map (Int.castRingHom R)) ⬝ᵥ evalVec (order ν B J) w =
      signature (B.map (beval w)) z m := by
  rw [← dotProduct_mulVec, carrier_mulVec, dot_row]

variable {k : Type} [Field k]

private lemma row_ext {σ : Type} [Fintype σ] {v v' : Mon σ J → k}
    (hc : J < Nat.card k) (h : ∀ z, v ⬝ᵥ evalVec J z = v' ⬝ᵥ evalVec J z) : v = v' := by
  have hall (x) : v ⬝ᵥ x = v' ⬝ᵥ x := by
    have hx := Submodule.mem_top (R := k) (x := x)
    rw [← span_evalVec_open 1 one_ne_zero (.inr (by simpa))] at hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨_, _, rfl⟩ := hx; exact h _
    | zero => simp
    | add _ _ _ _ i j => rw [dotProduct_add, i, j, dotProduct_add]
    | smul _ _ _ i => rw [dotProduct_smul, i, dotProduct_smul]
  classical
  funext i
  simpa using hall (Pi.single i 1)

lemma active [Fintype α] (hc : J < Nat.card k) {w : κ → k}
    (h : Focused (B.map (beval w))) (j : α × Mon (Coord ι ν) J) :
    (lift B j).map (Int.castRingHom k) *ᵥ evalVec (order ν B J) w =
      Pi.single j ((B.map (beval w)).d ^ J) := by
  have hr : row (B.map (beval w)) j.2 = Pi.single j.2 ((B.map (beval w)).d ^ J) := by
    apply row_ext hc
    intro z
    rw [dotProduct_comm, dot_row, signature_focus h, single_dotProduct]
  have hd (v : α × Mon (Coord ι ν) J → k) :
      v ⬝ᵥ ((lift B j).map (Int.castRingHom k) *ᵥ evalVec (order ν B J) w) =
        v ⬝ᵥ Pi.single j ((B.map (beval w)).d ^ J) := by
    rw [dotProduct_mulVec, lift_vecMul, ← dotProduct_mulVec, carrier_mulVec, hr,
      dotProduct_single, dotProduct_single]
  funext i
  simpa only [single_dotProduct, one_mul] using hd (Pi.single i 1)

lemma shift [Fintype α] (hc : order ν B J < Nat.card k) {M : Matrix κ κ k}
    {g : GL ι k} {c : k}
    (h : ∀ w, Along g c (B.map (beval w)) (B.map (beval (M *ᵥ w))))
    (j : α × Mon (Coord ι ν) J) (z : Coord ι ν → k) (v : α → k) :
    (((fun i => v i.1 * evalVec J z i.2) ᵥ* (lift B j).map (Int.castRingHom k)) ᵥ*
      affMat (order ν B J) M 0) =
    c ^ J • ((fun i => v i.1 * evalVec J (translate z g.val) i.2) ᵥ*
      (lift B j).map (Int.castRingHom k)) := by
  apply row_ext hc
  intro w
  rw [← dotProduct_mulVec, affMat_mulVec_evalVec_linear, lift_vecMul, lift_vecMul]
  change ((v j.1 • evalVec J z) ᵥ* _) ⬝ᵥ _ = (c ^ J •
    ((v j.1 • evalVec J (translate z g.val)) ᵥ* _)) ⬝ᵥ _
  rw [smul_vecMul, smul_vecMul, smul_dotProduct, smul_dotProduct, smul_dotProduct,
    carrier_signature, carrier_signature, signature_along (h w), smul_comm (c ^ J)]
  rfl

end OAI.NumberTheory.Transcendence.Exponential.Displacement.Amp
