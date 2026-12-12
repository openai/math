module

public import OAI.NumberTheory.Transcendence.Shared.Matrix.ShiftMore
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Filtered periods

A triangular system of semilinear invariance equations having a solution
(period matrix) has a triangular solution, over a local ring with residue
characteristic zero. This lets us pass to associated graded solution matrices,
and catch discrepancies from a candidate intertwiner on associated graded.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.FF.Pmt

variable {n G R S : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S]

/-- Solvability of a semilinear system. -/
def Trivial (σ : G → R →+* R) (T : G → Matrix n n R) : Prop :=
  ∃ P : Matrix n n R, IsUnit P ∧ ∀ g, T g * P.map (σ g) = P

/-- Triangular solvability of a semilinear system. -/
def TriTrivial (w : n → ℤ) (σ : G → R →+* R) (T : G → Matrix n n R) : Prop :=
  ∃ P : Matrix n n R, IsUnit P ∧ ShiftGE w w 0 P ∧ ∀ g, T g * P.map (σ g) = P

variable {σ : G → R →+* R} {T : G → Matrix n n R} {w : n → ℤ}

section
variable {F : Type*} [FunLike F R S] [RingHomClass F R S]

lemma mm_unit (f : F) {P : Matrix n n R} (h : IsUnit P) : IsUnit (P.map f) :=
  h.map (RingHomClass.toRingHom f).mapMatrix

lemma mm_det (f : F) (P : Matrix n n R) : f P.det = (P.map f).det :=
  (RingHomClass.toRingHom f).map_det P

omit [Fintype n] in
lemma mm_one (f : F) : (1 : Matrix n n R).map f = 1 :=
  Matrix.map_one _ (map_zero f) (map_one f)

section
omit [Fintype n] [DecidableEq n]

lemma mm_sub (f : F) (P Q : Matrix n n R) : (P-Q).map f = P.map f - Q.map f :=
  Matrix.map_sub _ (map_sub f) _ _

lemma mm_add (f : F) (P Q : Matrix n n R) : (P+Q).map f = P.map f + Q.map f :=
  Matrix.map_add _ (map_add f) _ _

lemma mm_smul (f : F) (x : R) (P : Matrix n n R) :
    (x • P).map f = f x • P.map f :=
  Matrix.ext fun i j => map_mul f x (P i j)

end

lemma Trivial.map (h : Trivial σ T) {τ : G → S →+* S} (f : F)
    (hf : ∀ g x, f (σ g x) = τ g (f x)) :
    Trivial τ (fun g => (T g).map f) := by
  obtain ⟨P,hP,hg⟩ := h
  refine ⟨_, mm_unit f hP, fun g => ?_⟩
  rw [show (P.map f).map (τ g) = (P.map (σ g)).map f from
    Matrix.ext fun i j => (hf g _).symm, ← Matrix.map_mul, hg]

end

lemma TriTrivial.graded (h : TriTrivial w σ T)
    (ht : ∀ g, ShiftGE w w 0 (T g)) :
    Trivial σ (fun g => shiftPart w w 0 (T g)) := by
  obtain ⟨P,hP,hPs,hg⟩ := h
  refine ⟨_, hPs.unit_grade hP, fun g => ?_⟩
  rw [← shiftPart_map, ← (ht g).part_mul_zero (hPs.map (σ g)), hg]

/-- Leading discrepancy of a near intertwiner. -/
lemma discrepancy {U : G → Matrix n n R}
    (ht : TriTrivial w σ T) (hu : TriTrivial w σ U)
    (hts : ∀ g, ShiftGE w w 0 (T g)) (hus : ∀ g, ShiftGE w w 0 (U g))
    (X : Matrix n n R) (d : ℤ)
    (he : ∀ g, ShiftGE w w d (T g * X.map (σ g) - X * U g)) :
    ∃ Y : Matrix n n R, ∀ g,
      shiftPart w w d (T g * X.map (σ g) - X * U g) =
        shiftPart w w 0 (T g) * Y.map (σ g) - Y * shiftPart w w 0 (U g) := by
  obtain ⟨_, ⟨P,rfl⟩, ps, pg⟩ := ht
  obtain ⟨Q, qu, qs, qg⟩ := hu
  let A := P⁻¹.val * (X * Q)
  have ha : X * Q = P.val * A := (P.mul_inv_cancel_left _).symm
  have q0 := qs.unit_grade qu
  obtain ⟨Y,hY⟩ : ∃ Y, Y * shiftPart w w 0 Q = shiftPart w w 0 P.val * shiftPart w w d A :=
    ⟨_ * q0.unit⁻¹.val, q0.unit.inv_mul_cancel_right _⟩
  refine ⟨Y, fun g => ?_⟩
  have hf : (T g * X.map (σ g) - X * U g) * Q.map (σ g) =
      P.val * (A.map (σ g) - A) := by
    rw [sub_mul, mul_assoc, ← Matrix.map_mul, ha, Matrix.map_mul, ← mul_assoc, pg,
      mul_assoc X, qg, ha, mul_sub]
  have fs : ShiftGE w w d (A.map (σ g) - A) := by
    rw [← P.inv_mul_cancel_left (A.map _ - A), ← hf]
    exact ps.inv.zero_mul ((he g).mul_zero (qs.map (σ g)))
  apply (mm_unit (σ g) q0).mul_right_cancel
  rw [sub_mul, mul_assoc, ← Matrix.map_mul, hY,
    ← shiftPart_map, ← (he g).part_mul_zero (qs.map (σ g)),
    hf, ps.part_zero_mul fs, shiftPart_sub, shiftPart_map, mul_sub,
    mul_assoc Y, ← (hus g).part_mul_zero (qs.map (σ g)), qg, hY,
    Matrix.map_mul, ← mul_assoc, ← shiftPart_map P.val,
    ← (hts g).part_mul_zero (ps.map (σ g)), pg]

namespace TriProof

/- Achieve triangular solvability. We can pose column-wise systems
`H_j(P)*U[:,j] = e_j` characterizing an opposite-unipotent U such that
P U is triangular. When solvable uniquely, semilinear equivariance
forces U invariant. And we can arrange the big-cell condition by
varying P over constant changes of basis. -/

omit [Fintype n] in
def H (w : n → ℤ) (P : Matrix n n R) (j : n) : Matrix n n R :=
  .of fun i k => if w i < w j then P i k else (1 : Matrix n n R) i k

omit [Fintype n] in
lemma H_one (j : n) : H w (1 : Matrix n n R) j = 1 :=
  Matrix.ext fun _ _ => ite_self _

omit [Fintype n] in
lemma H_map (P : Matrix n n R) (j : n) (f : R →+* S) :
    (H w P j).map f = H w (P.map f) j := by
  ext i k
  simp only [H, Matrix.of_apply, Matrix.map_apply]
  split
  · rfl
  · exact congr($(mm_one (n := n) f) i k)

lemma H_mul (P U : Matrix n n R) (i j : n) :
    (H w P j * U) i j = if w i < w j then (P * U) i j else U i j := by
  rw [Matrix.mul_apply]
  split
  · simp only [H, Matrix.of_apply, ite_eq_left ‹_›, ← Matrix.mul_apply]
  · simp only [H, Matrix.of_apply, ite_eq_right ‹_›, ← Matrix.mul_apply, one_mul]

lemma H_spec (P U : Matrix n n R) :
    (∀ i j, (H w P j * U) i j = (1 : Matrix n n R) i j) ↔
      ShiftGE w w 0 (P * U) ∧ ShiftGE (-w) (-w) 1 (U - 1) := by
  constructor
  · intro h
    constructor
    · intro i j hij
      rw [← ShiftGE.one (R:=R) hij, ← h, H_mul, ite_eq_left (sub_neg.mp hij)]
    · intro i j hij
      simp only [Pi.neg_apply] at hij
      rw [Matrix.sub_apply, ← h, H_mul, ite_eq_right (by omega), sub_self]
  · rintro ⟨h,h'⟩ i j
    rw [H_mul]
    split
    · rw [h (sub_neg.mpr ‹_›), ShiftGE.one (sub_neg.mpr ‹_›)]
    · exact sub_eq_zero.mp (h' (i:=i) (j:=j) (by simp only [Pi.neg_apply]; omega))

lemma of_bigCell (P : Matrix n n R) (p : IsUnit P) (ph : ∀ j, IsUnit (H w P j))
    (pg : ∀ g, T g * P.map (σ g) = P) (ht : ∀ g, ShiftGE w w 0 (T g)) :
    TriTrivial w σ T := by
  let U : Matrix n n R := .of fun i j => (ph j).unit⁻¹.val i j
  have eqn : ∀ i j, (H w P j * U) i j = (1 : Matrix n n R) i j :=
    fun i j => congr($(Units.mul_inv (ph j).unit) i j)
  have uniq (V) (h : ∀ i j, (H w P j * V) i j = (1 : Matrix n n R) i j) : V = U := by
    ext i j
    have hv : (ph j).unit⁻¹.val * (H w P j * V) = V := Units.inv_mul_cancel_left _ V
    rw [← hv, Matrix.mul_apply]
    simp only [h, ← Matrix.mul_apply, mul_one]
    rfl
  obtain ⟨hs,ho⟩ := (H_spec _ _).mp eqn
  have uu : IsUnit U := by simpa using ho.isNilpotent.isUnit_one_add
  refine ⟨_, p.mul uu, hs, fun g => ?_⟩
  have hg : U.map (σ g) = U := by
    refine uniq _ ((H_spec _ _).mpr ⟨?_,?_⟩)
    · have := (ht g).mul_zero (hs.map (σ g))
      rwa [Matrix.map_mul, ← mul_assoc, pg] at this
    · have := ho.map (σ g)
      rwa [mm_sub, mm_one] at this
  rw [Matrix.map_mul, hg, ← mul_assoc, pg]

/-- Big-cell determinant. -/
def test (w : n → ℤ) (P : Matrix n n R) : R :=
  P.det * ∏ j, (H w P j).det

lemma test_map (P : Matrix n n R) (f : R →+* S) : f (test w P) = test w (P.map f) := by
  simp only [test, map_mul, map_prod, mm_det, H_map]

variable {k : Type*} [Field k] [CharZero k]

open MvPolynomial in
lemma general_position (w : n → ℤ) (P : Matrix n n k) (h : IsUnit P) :
    ∃ Q : Matrix n n ℕ, test w (P * Q.map Nat.cast) ≠ 0 := by
  let A : Matrix n n (MvPolynomial (n × n) k) := .of fun i j => X (i,j)
  let F := test w (P.map C * A)
  have he (x : n × n → k) (B : Matrix n n k) (hx : ∀ i j, x (i,j) = B i j) :
      eval x F = test w (P * B) := by
    unfold F
    rw [test_map, Matrix.map_mul,
      show (P.map C).map (eval x) = P from Matrix.ext fun i j => eval_C _,
      show A.map (eval x) = B from Matrix.ext fun i j => (eval_X _).trans (hx i j)]
  by_contra! hzero
  have hz : F = 0 := by
    apply funext_set (fun _ => Set.range Nat.cast)
      (fun _ => Set.infinite_range_of_injective (Nat.cast_injective (R := k)))
    intro x hx
    choose m hm using show ∀ i j, ∃ m : ℕ, (m : k) = x (i,j)
      from fun i j => hx _ (Set.mem_univ (i,j))
    rw [he x ((Matrix.of m).map Nat.cast) (fun i j => (hm i j).symm), hzero, map_zero]
  have := he (fun ij => h.unit⁻¹.val ij.1 ij.2) h.unit⁻¹.val (fun _ _ => rfl)
  rw [hz, map_zero, show P * h.unit⁻¹.val = 1 from h.unit.mul_inv] at this
  simp [test, H_one] at this

end TriProof

open TriProof in
theorem Trivial.tri (h : Trivial σ T) (ht : ∀ g, ShiftGE w w 0 (T g))
    {k : Type*} [Field k] [CharZero k] (θ : R →+* k) (loc : ∀ x, θ x ≠ 0 → IsUnit x) :
    TriTrivial w σ T := by
  obtain ⟨P,p,pg⟩ := h
  obtain ⟨Q,hQ⟩ := general_position w _ (mm_unit θ p)
  have hu : IsUnit (test w (P * Q.map Nat.cast)) := by
    apply loc
    rwa [test_map, Matrix.map_mul,
      show (Q.map Nat.cast).map θ = Q.map Nat.cast from Matrix.ext fun _ _ => map_natCast θ _]
  unfold test at hu
  refine of_bigCell (P * Q.map Nat.cast) ?_ (fun j => ?_) (fun g => ?_) ht
  · exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_dvd_unit (dvd_mul_right ..) hu)
  · refine (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_dvd_unit ?_ hu)
    apply dvd_mul_of_dvd_right
    exact Finset.dvd_prod_of_mem (fun j => (H w _ j).det) (Finset.mem_univ j)
  · rw [Matrix.map_mul, ← mul_assoc, pg,
      show (Q.map Nat.cast).map (σ g) = Q.map Nat.cast from
        Matrix.ext fun _ _ => map_natCast (σ g) _]

end OAI.NumberTheory.Transcendence.FF.Pmt
