import OAI.RepresentationTheory.Algebraic.GL2

/-!
Adjoint matrix coefficients and the action of the center of the general linear group in dimension
two.
-/

namespace OAI.RepresentationTheory.Algebraic

noncomputable section

open scoped Classical TensorProduct
open Module

private theorem prod_weight
    {X : Type} (r : ℂˣ → X → X) (S : Set (X → ℂ)) (n : ℤ)
    (hs : ∀ f ∈ S, ∀ t x, f (r t x) = f x * (t : ℂ)^n)
    (l : List (X → ℂ)) (hl : ∀ f ∈ l, f ∈ S) (t : ℂˣ) (x : X) :
    l.prod (r t x) = l.prod x * (t : ℂ)^(l.length*n) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hl
    rw [List.prod_cons, Pi.mul_apply, Pi.mul_apply, List.length_cons, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, zpow_add₀ t.ne_zero, ih hl.2, hs a hl.1]
    ring

/-- Weight-zero part of an algebra generated in weights 0, ±1. -/
theorem balanced_invariant
    {X : Type} (r : ℂˣ → X → X) (S Pos Neg : Set (X → ℂ)) (Q : CoordinateRing X)
    (hp : ∀ f ∈ Pos, ∀ t x, f (r t x) = f x * (t : ℂ)^(1 : ℤ))
    (hn : ∀ f ∈ Neg, ∀ t x, f (r t x) = f x * (t : ℂ)^(-1 : ℤ))
    (hQ : ∀ f ∈ Pos, ∀ g ∈ Neg, f * g ∈ Q)
    (hs : ∀ f ∈ S, f ∈ Pos ∨ f ∈ Neg ∨ (f ∈ Q ∧ ∀ t x, f (r t x) = f x))
    {f : X → ℂ} (hf : f ∈ Algebra.adjoin ℂ S) (hi : ∀ t x, f (r t x) = f x) :
    f ∈ Q := by
  let p : (X → ℂ) →ₗ[ℂ] X → ℂ := LinearMap.pi fun x =>
    laurent 0 ∘ₗ LinearMap.pi (fun t => LinearMap.proj (r t x))
  have pmul (u : X → ℂ) (hu : ∀ t x, u (r t x) = u x) (v : X → ℂ) :
      p (u * v) = u * p v := by
    funext x
    change laurent 0 (fun t => u (r t x) * v (r t x)) = _
    simp only [hu, map_mul_fun]
    rfl
  let ok (g : X → ℂ) :=
    ∀ l u : List (X → ℂ), (∀ a ∈ l, a ∈ Pos) → (∀ b ∈ u, b ∈ Neg) →
      p (g * (l.prod * u.prod)) ∈ Q
  have gen₀ (f : X → ℂ) (hf : f ∈ Q) (hi : ∀ t x, f (r t x) = f x)
      (g : X → ℂ) (hg : ok g) : ok (f * g) := by
    intro l u hl hu
    rw [mul_assoc, pmul f hi]
    exact Q.mul_mem hf (hg l u hl hu)
  have stable : ∀ g, ok g → ok (f * g) := by
    clear hi
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      intro g hg
      rcases hs f hf with h|h|⟨h,e⟩
      · intro l u hl hu
        convert hg (f::l) u (by simpa [h] using hl) hu using 1
        rw [List.prod_cons]
        congr 1; ring
      · intro l u hl hu
        convert hg l (f::u) hl (by simpa [h] using hu) using 1
        rw [List.prod_cons]
        congr 1; ring
      · exact gen₀ f h e g hg
    | algebraMap c => exact gen₀ _ (Q.algebraMap_mem c) (fun _ _ => rfl)
    | add _ _ _ _ ih ih' =>
      intro g hg l u hl hu
      rw [add_mul, add_mul, map_add]
      exact Q.add_mem (ih g hg l u hl hu) (ih' g hg l u hl hu)
    | mul _ _ _ _ ih ih' =>
      intro g hg
      rw [mul_assoc]
      exact ih _ (ih' g hg)
  have ok₁ : ok 1 := by
    intro l u hl hu
    rw [one_mul]
    have e : p (l.prod * u.prod) =
        if l.length = u.length then l.prod * u.prod else 0 := by
      funext x
      have h : (fun t => l.prod (r t x) * u.prod (r t x)) =
          (fun t : ℂˣ => (l.prod x * u.prod x) * (t : ℂ)^(l.length-(u.length : ℤ))) := by
        funext t
        rw [prod_weight r Pos _ hp l hl, prod_weight r Neg _ hn u hu,
          mul_one, mul_neg_one, sub_eq_add_neg, zpow_add₀ t.ne_zero]
        ring
      change laurent 0 (fun t => l.prod (r t x) * u.prod (r t x)) = _
      rw [h, map_mul_fun, laurent_zpow]
      simp only [sub_eq_zero, Nat.cast_inj]
      split <;> simp
    rw [e]
    split
    next h =>
      clear e
      induction l generalizing u with
      | nil => cases u <;> simp at h ⊢
      | cons a l ih =>
        cases u with
        | nil => simp at h
        | cons b u =>
          simp only [List.mem_cons, forall_eq_or_imp] at hl hu
          simp at h
          rw [List.prod_cons, List.prod_cons, mul_mul_mul_comm]
          exact Q.mul_mem (hQ a hl.1 b hu.1) (ih u hl.2 hu.2 h)
    exact Q.zero_mem
  have : p 1 = 1 := by
    funext x
    change laurent 0 (fun _ => 1) = 1
    simpa using laurent_zpow 0 0
  have h := stable 1 ok₁ [] [] (by simp) (by simp)
  rwa [List.prod_nil, one_mul, mul_one, pmul f hi, this, mul_one] at h

namespace GL2

section Ring
variable {R S : Type} [CommRing R] [CommRing S]

abbrev MatrixTwo (R : Type) := Matrix (Fin 2) (Fin 2) R

/-- Matrix unit. -/
def matrixUnit (i j : Fin 2) : MatrixTwo R := Matrix.single i j 1

theorem sum_e (A : MatrixTwo R) : ∑ i, ∑ j, A i j • matrixUnit i j = A := by
  simpa [matrixUnit, Matrix.smul_single] using! Matrix.sum_sum_single A

theorem e_one : (matrixUnit 1 1 : MatrixTwo R) = 1 - matrixUnit 0 0 := by
  rw [eq_sub_iff_add_eq, add_comm]
  simpa [matrixUnit, Fin.sum_univ_two] using Matrix.sum_single_one (m := Fin 2) (α := R)

theorem map_e (φ : R →+* S) (i j : Fin 2) :
    (matrixUnit i j).map φ = matrixUnit i j := by
  ext a b; simp [matrixUnit, Matrix.single_apply]

def Ad (g : (MatrixTwo R)ˣ) : MatrixTwo R →ₐ[R] MatrixTwo R where
  toFun A := g.val * A * g.inv
  map_one' := by rw [mul_one, g.val_inv]
  map_mul' A B := by
    simp only [mul_assoc]
    rw [← mul_assoc g.inv, g.inv_val, one_mul]
  map_add' A B := by rw [mul_add, add_mul]
  map_zero' := by rw [mul_zero, zero_mul]
  commutes' r := by rw [← Algebra.commutes, mul_assoc, g.val_inv, mul_one]

theorem Ad_apply (g : (MatrixTwo R)ˣ) (A : MatrixTwo R) :
    Ad g A = g.val * A * g.inv := rfl

@[simp] theorem Ad_one (A : MatrixTwo R) : Ad 1 A = A := by simp [Ad_apply]

theorem Ad_mul (g h : (MatrixTwo R)ˣ) (A : MatrixTwo R) :
    Ad (g*h) A = Ad g (Ad h A) := by
  simp only [Ad_apply, Units.val_mul, show (g*h).inv = h.inv * g.inv from rfl, mul_assoc]

theorem Ad_e (g : (MatrixTwo R)ˣ) (i j a b : Fin 2) :
    Ad g (matrixUnit i j) a b = g.val a i * g.inv j b := by
  fin_cases i <;> fin_cases j <;> simp [Ad_apply, Matrix.mul_apply, matrixUnit, Matrix.single_apply]

theorem Ad_inv_e (g : (MatrixTwo R)ˣ) (i j a b : Fin 2) :
    Ad g⁻¹ (matrixUnit i j) a b = Ad g (matrixUnit b a) j i := by
  rw [Ad_e, Ad_e]
  exact mul_comm ..

theorem Ad_sum (g : (MatrixTwo R)ˣ) (A : MatrixTwo R) :
    ∑ i, ∑ j, A i j • Ad g (matrixUnit i j) = Ad g A := by
  simp only [← map_smul, ← map_sum, sum_e]

private def diagFirstAux : R →* MatrixTwo R where
  toFun z := Matrix.diagonal ![z, 1]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' z w := by
    rw [Matrix.diagonal_mul_diagonal]
    congr
    ext i; fin_cases i <;> simp

def diagFirst : Rˣ →* (MatrixTwo R)ˣ := Units.map diagFirstAux

@[simp] theorem diagFirst_val (z : Rˣ) : (diagFirst z).val = Matrix.diagonal ![(z : R), 1] := rfl

theorem Ad_diagFirst (z : Rˣ) (A : MatrixTwo R) (i j : Fin 2) :
    Ad (diagFirst z) A i j = ![(z : R), 1] i * A i j * ![((z⁻¹) : Rˣ).val, 1] j := by
  have h : (diagFirst z).inv = (diagFirst z⁻¹).val := by rw [map_inv]; rfl
  rw [Ad_apply, h, diagFirst_val, diagFirst_val, Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem Ad_diagFirst₀ (z : Rˣ) (i : Fin 2) :
    Ad (diagFirst z) (matrixUnit i i) = matrixUnit i i := by
  ext a b; rw [Ad_diagFirst]
  fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [matrixUnit]

theorem Ad_diagFirst₁ (z : Rˣ) :
    Ad (diagFirst z) (matrixUnit 0 1) = (z : R) • matrixUnit 0 1 := by
  ext a b; rw [Ad_diagFirst]
  fin_cases a <;> fin_cases b <;> simp [matrixUnit]

theorem Ad_diagFirst₂ (z : Rˣ) :
    Ad (diagFirst z) (matrixUnit 1 0) = (z⁻¹).val • matrixUnit 1 0 := by
  ext a b; rw [Ad_diagFirst]
  fin_cases a <;> fin_cases b <;> simp [matrixUnit]

end Ring

theorem Ad_center (z : ℂˣ) (A : M) : Ad (center z) A = A := by
  rw [Ad_apply, center_val]
  change _ * _ * ((z : ℂ)⁻¹ • 1) = _
  rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one, inv_smul_smul₀ z.ne_zero]

theorem poly_Ad (A : M) : IsPolynomial (coord True) (fun g => Ad g A) :=
  poly_coord.mpr ⟨(poly_val.mul (IsPolynomial.const A)).mul poly_inv, fun _ z g => by
    rw [Ad_mul, Ad_center]⟩

private def adjointCoeff (i j a b : Fin 2) (g : G) : ℂ := Ad g (matrixUnit i j) a b

private def adjointCoeffs : Set (G → ℂ) := {f | ∃ i j a b, f = adjointCoeff i j a b}

private theorem adjoin_eq : Algebra.adjoin ℂ adjointCoeffs = coord True := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨i, j, a, b, rfl⟩
    exact IsPolynomial.scalar.mp ((poly_Ad _).map (Matrix.entryLinearMap ℂ _ a b))
  · intro f hf
    obtain ⟨hO, h⟩ := mem_coord.mp hf
    refine balanced_invariant (fun t g => center t * g) _
      (Set.range fun ij : Fin 2 × Fin 2 => fun g : G => g.val ij.1 ij.2)
      (Set.range fun ij : Fin 2 × Fin 2 => fun g : G => g.inv ij.1 ij.2)
      _ ?_ ?_ ?_ ?_ hO (h trivial)
    · rintro _ ⟨⟨a, b⟩, rfl⟩ z g
      simp [mul_comm]
    · rintro _ ⟨⟨a, b⟩, rfl⟩ z g
      change (g.inv * ((z : ℂ)⁻¹ • 1)) a b = _
      rw [mul_smul_comm, mul_one, Matrix.smul_apply]
      simp [mul_comm]
    · rintro _ ⟨⟨a, i⟩, rfl⟩ _ ⟨⟨j, b⟩, rfl⟩
      exact Algebra.subset_adjoin ⟨i, j, a, b, funext fun g => (Ad_e ..).symm⟩
    · rintro _ (h|h)
      · exact .inl h
      · exact .inr (.inl h)

/-- Conjugation test for projective regularity. -/
theorem reg_Ad {X : Type} {Q : CoordinateRing X} {f : X → G} :
    IsRegular Q (coord True) f ↔ ∀ i j, IsPolynomial Q (fun x => Ad (f x) (matrixUnit i j)) := by
  constructor
  · exact fun h i j => (poly_Ad _).comp h
  · intro h
    rw [← adjoin_eq]
    apply IsRegular.adjoin
    rintro _ ⟨i, j, a, b, rfl⟩
    exact IsPolynomial.scalar.mp ((h i j).map (Matrix.entryLinearMap ℂ _ a b))

/-- Right-diagonal-invariant projective coordinates are polynomial in the projector. -/
theorem projector
    {Q : CoordinateRing G} (he : IsPolynomial Q (fun g => Ad g (matrixUnit 0 0)))
    {f : G → ℂ} (hf : f ∈ coord True)
    (hi : ∀ t g, f (g * diagFirst t) = f g) : f ∈ Q := by
  have hd (i a b : Fin 2) : adjointCoeff i i a b ∈ Q := by
    have h : IsPolynomial Q (fun g => Ad g (matrixUnit i i)) := by
      fin_cases i
      · exact he
      · change IsPolynomial Q (fun g => Ad g (matrixUnit 1 1))
        simp only [e_one, map_sub, map_one]
        exact (IsPolynomial.const 1).sub he
    exact IsPolynomial.scalar.mp (h.map (Matrix.entryLinearMap ℂ _ a b))
  rw [← adjoin_eq] at hf
  refine balanced_invariant (fun t g => g * diagFirst t) adjointCoeffs
    {f | ∃ a b, f = adjointCoeff 0 1 a b} {f | ∃ a b, f = adjointCoeff 1 0 a b}
    _ ?_ ?_ ?_ ?_ hf hi
  · rintro _ ⟨a, b, rfl⟩ t g
    simp [adjointCoeff, Ad_mul, Ad_diagFirst₁, mul_comm]
  · rintro _ ⟨a, b, rfl⟩ t g
    simp [adjointCoeff, Ad_mul, Ad_diagFirst₂, mul_comm]
  · rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩
    convert Q.mul_mem (hd 0 a d) (hd 1 c b) using 1
    ext
    simp only [Pi.mul_apply, adjointCoeff, Ad_e]
    ring
  · rintro _ ⟨i, j, a, b, rfl⟩
    by_cases h : i = j
    · subst j
      exact .inr (.inr ⟨hd i a b, by simp [adjointCoeff, Ad_mul, Ad_diagFirst₀]⟩)
    fin_cases i <;> fin_cases j
    · exact (h rfl).elim
    · exact .inl ⟨a, b, rfl⟩
    · exact .inr (.inl ⟨a, b, rfl⟩)
    · exact (h rfl).elim

end GL2

end

end OAI.RepresentationTheory.Algebraic
