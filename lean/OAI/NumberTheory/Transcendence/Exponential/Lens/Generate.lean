module
public import OAI.NumberTheory.Transcendence.Exponential.Lens.Basic
public import OAI.NumberTheory.Transcendence.Drive.RSys
import OAI.NumberTheory.Transcendence.Groups.RationalPoint

/-!
# Lenses and subquotients

If A admits a lens from Y then so does any subquotient. For surjections choose
a rational right inverse on the Betti side (not required to be a system map) and
clear denominators. Dualize to handle injections.

For any ready vertex, its system admits a lens from (the system of) some ready
vertex. By closure under sums, this extends to systems generated from them under
tensor operations and subquotients.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lens

open Groups Drive Matrix MvPolynomial

variable {m n u : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
variable [DecidableEq u] [Fintype u] {K : IntermediateField ℚ ℂ}

section

variable {I : Type*} {Y : RSys K I u} {A : RSys K I m} {D : RSys K I n} {a : u → ℤ}

omit [DecidableEq m] [DecidableEq n] in
private lemma integral {p : Matrix n m ℂ} (hp : IsRationalPoint ℚ p) :
    ∃ (r : ℤ) (f : Matrix n m ℤ), r ≠ 0 ∧ f.map (Int.castRingHom ℂ) = (r : ℂ) • p := by
  obtain ⟨p, rfl⟩ := isRationalPoint_matrix_iff_range.mp hp
  obtain ⟨r, hr⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun ij : n × m => p ij.1 ij.2)
  choose f hf using hr
  refine ⟨r, of (fun i j => f (i, j)), nonZeroDivisors.ne_zero r.property, ?_⟩
  ext i j
  simpa [zsmul_eq_mul] using congrArg (algebraMap ℚ ℂ) (hf (i, j))

section

variable {R S : Type} [CommRing R] [CommRing S]

private def push (P : Pair m (MvPolynomial u R)) (f : Matrix n m R)
    (s : Matrix m n ℤ) (b : ℤ) : Pair n (MvPolynomial u R) :=
  P.image (f.map C) (s.map (Int.castRingHom _)) b

omit [DecidableEq m] [DecidableEq n] [Fintype n] [DecidableEq u] [Fintype u] in
private lemma map_push (P : Pair m (MvPolynomial u R)) (f : Matrix n m R)
    (s : Matrix m n ℤ) (b : ℤ) (g : R →+* S) (x : u → S) :
    (push P f s b).map (eval₂Hom g x) =
      (P.map (eval₂Hom g x)).image (f.map g) (s.map (Int.castRingHom _)) b := by
  rw [push, Pair.map_image, map_intCast]
  congr 1
  · ext; simp
  · ext; exact map_intCast (eval₂Hom g x) _

end

lemma LensAt.of_surjective (L : LensAt Y A a) {p : Matrix n m ℂ}
    (hp : A.IsHom D p) (hp' : Function.Surjective p.mulVec) : Nonempty (LensAt Y D a) := by
  obtain ⟨j, hj, hj'⟩ := hp.rat.exists_rightInverse hp'
  obtain ⟨r, f, hr, hf⟩ := integral hp.rat
  obtain ⟨t, s, ht, hs⟩ := integral hj
  obtain ⟨q, hq⟩ := isRationalPoint_matrix_iff_range.mp hp.rat_dR
  let f' := (r : K) • q
  refine ⟨⟨push L.B f s (r * t), push L.R f' s (r * t), ?_, ?_, ?_⟩⟩
  · rw [beval, map_push, Int.cast_id, show ⇑(Int.castRingHom ℤ) = id from funext fun _ => Int.cast_id,
      Matrix.map_id, Matrix.map_id]
    apply L.focus.image (mul_ne_zero hr ht)
    apply Matrix.map_injective (show Function.Injective (Int.castRingHom ℂ) from Int.cast_injective)
    dsimp only
    rw [Matrix.map_mul, hf, hs, Matrix.smul_mul, Matrix.mul_smul, hj', smul_smul,
      Matrix.map_smul' _ _ _ (_root_.map_mul _), _root_.map_mul, Matrix.map_one]
    all_goals simp
  · obtain ⟨c, hc, h⟩ := L.alongP
    refine ⟨_, hc, fun x => ?_⟩
    rw [beval, reval, map_push, map_push]
    refine (h x).image _ _ ?_
    have : f'.map (algebraMap K ℂ) = (r : ℂ) • q.map (algebraMap K ℂ) := by
      ext; simp [f']
    rw [hf, this, hq, RSys.dR, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc _ _ A.P.val,
      Units.inv_mul, Matrix.mul_one]
  · intro i
    obtain ⟨c, hc, h⟩ := L.alongT i
    refine ⟨_, hc, fun x => ?_⟩
    rw [beval, beval, map_push, map_push]
    refine (h x).image _ _ ?_
    rw [hf, Matrix.smul_mul, Matrix.mul_smul, hp.comm]

private lemma hom_dual {p : Matrix n m ℂ} (hp : A.IsHom D p) :
    D.dual.IsHom A.dual pᵀ where
  rat := isRationalPoint_matrix_iff.mpr fun i j => isRationalPoint_matrix_iff.mp hp.rat j i
  rat_dR := by
    have : D.dual.dR A.dual pᵀ = (A.dR D p)ᵀ := by
      rw [RSys.dR, RSys.dR, transpose_mul, transpose_mul, Matrix.mul_assoc]
      rfl
    rw [this]
    exact isRationalPoint_matrix_iff.mpr fun i j => isRationalPoint_matrix_iff.mp hp.rat_dR j i
  comm i := by
    simp only [RSys.dual_T, glDual_val, ← transpose_mul]
    congr 1
    calc
      _ = ((D.T i)⁻¹).val * ((p * (A.T i).val) * ((A.T i)⁻¹).val) := by
        rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      _ = _ := by rw [hp.comm, Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

lemma LensAt.of_injective (L : LensAt Y A a) {j : Matrix m n ℂ}
    (hj : D.IsHom A j) (hj' : Function.Injective j.mulVec) : Nonempty (LensAt Y D a) := by
  obtain ⟨p, _, hp⟩ := hj.rat.exists_leftInverse hj'
  have : Function.Surjective jᵀ.mulVec := mulVec_surjective_iff_exists_right_inverse.mpr
    ⟨pᵀ, by rw [← transpose_mul, hp, transpose_one]⟩
  obtain ⟨M⟩ := L.dual.of_surjective (hom_dual hj) this
  exact ⟨M.dual⟩

lemma LensAt.of_subquotient (L : LensAt Y A a) (h : D.Subquotient A) :
    Nonempty (LensAt Y D a) := by
  obtain ⟨_, _, _, _, hj, hj', hp, hp'⟩ := h
  obtain ⟨L'⟩ := L.of_injective hj hj'
  exact L'.of_surjective hp hp'

end

variable {S : Set Nat.Primes}

private def variablePair (m R : Type) [CommRing R] : Pair m (MvPolynomial (m × m) R) :=
  ⟨of (fun i j => X (j, i)), 1⟩

private lemma variablePair_along {R : Type} [CommRing R] (f : R →+* ℂ) (g : GL m ℂ)
    (x : m × m → ℂ) :
    Along g 1 ((variablePair m ℤ).map (beval x))
      ((variablePair m R).map (eval₂Hom f ((glCopies m g).val *ᵥ x))) := by
  constructor
  · rw [one_smul]
    ext i j
    simp [variablePair, beval, mul_apply, glCopies_mulVec]
    rfl
  · simp [variablePair]

lemma lens_copies (V : Vertex K m) (S : Set Nat.Primes) :
    ∃ a, Nonempty (LensAt ((V.copies m).sys S) (V.sys S) a) := by
  refine ⟨(fun p => (1 : Matrix m m ℤ) p.2 p.1),
    ⟨⟨variablePair m ℤ, variablePair m qbar, ?_, ?_, ?_⟩⟩⟩
  · constructor
    · ext; simp [variablePair, beval]
    · simp [variablePair]
  · exact ⟨1, one_ne_zero, variablePair_along _ V.P⟩
  · intro i
    simp only [Vertex.sys_T, Vertex.copies_galC]
    exact ⟨1, one_ne_zero, variablePair_along _ _⟩

/-- Systems extracted by lenses from a ready vertex with continuous Galois action. -/
def Extracted (K : IntermediateField ℚ ℂ) (S : Set Nat.Primes) (Q : Prop) :
    RSys.Pred qbar (↥S × ↥(GK K)) :=
  fun _ _ _ A => ∃ (i : FI) (V : Vertex K i), V.Ready Q ∧ Continuous V.gal ∧
    ∃ a, Nonempty (LensAt (V.sys S) A a)

variable [Closure] {Q : Prop}

lemma extracted_sys {V : Vertex K m} (hv : V.Ready Q) (h : Continuous V.gal) (S : Set Nat.Primes) :
    Extracted K S Q (V.sys S) :=
  ⟨.of (m × m), V.copies m, hv.copies m, Vertex.continuous_gal_copies h, lens_copies V S⟩

lemma extracted_tensorClosed (K : IntermediateField ℚ ℂ) (S : Set Nat.Primes) (Q : Prop) :
    (Extracted K S Q).TensorClosed where
  unit :=
    ⟨.of Empty, Vertex.unit K Empty, Closure.empty _, continuous_const,
      0, ⟨LensAt.unit _ _⟩⟩
  sum := by
    rintro _ _ _ _ _ _ _ _ ⟨i, V, hv, hv', a, L⟩ ⟨j, W, hw, hw', b, M⟩
    refine ⟨.of (i ⊕ j), V.sum W, hv.sum hw, Vertex.continuous_gal_sum hv' hw',
      Sum.elim a b, ?_⟩
    rw [Vertex.sum_sys]
    exact ⟨(L.some.inl _ _).sum (M.some.inr _ _)⟩
  tens := by
    rintro _ _ _ _ _ _ _ _ ⟨i, V, hv, hv', a, L⟩ ⟨j, W, hw, hw', b, M⟩
    refine ⟨.of (i ⊕ j), V.sum W, hv.sum hw, Vertex.continuous_gal_sum hv' hw',
      Sum.elim a b, ?_⟩
    rw [Vertex.sum_sys]
    exact ⟨(L.some.inl _ _).tens (M.some.inr _ _)⟩
  dual := by
    rintro _ _ _ _ ⟨i, V, hv, hv', a, L⟩
    exact ⟨_, V, hv, hv', _, ⟨L.some.dual⟩⟩
  subquotient := by
    rintro _ _ _ _ _ _ _ _ ⟨i, V, hv, hv', a, L⟩ h
    exact ⟨_, V, hv, hv', _, L.some.of_subquotient h⟩

end OAI.NumberTheory.Transcendence.Exponential.Lens
