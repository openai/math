module

public import OAI.NumberTheory.ShaAV.Smooth.ParamsLinear
public import OAI.NumberTheory.ShaAV.Smooth.Affine

/-!
# Polynomial systems for implicit coordinates

When linear parameters separate tangent vectors at a point, one can combine
equations and parameters to get a square system with identity Jacobian at the
point. We put its source at the origin using shifted affine coordinates.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SAV

section
open MvPolynomial
variable {ι : Type*}

/-- Shift a polynomial by `c`. -/
def shiftPol (c : ι → ℂ) : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ :=
  bind₁ fun i => X i + C (c i)

lemma shiftPol_C (c : ι → ℂ) (z : ℂ) : shiftPol c (C z) = C z := by simp [shiftPol]

lemma shiftPol_X (c : ι → ℂ) (i : ι) : shiftPol c (X i) = X i + C (c i) := by simp [shiftPol]

lemma aeval_shiftPol {R : Type*} [CommSemiring R] [Algebra ℂ R]
    (c : ι → ℂ) (f : MvPolynomial ι ℂ) (z : ι → R) :
    aeval z (shiftPol c f) = aeval (fun i => z i + algebraMap ℂ R (c i)) f := by
  rw [shiftPol, aeval_bind₁]
  simp

lemma eval_shiftPol (c : ι → ℂ) (f : MvPolynomial ι ℂ) (z : ι → ℂ) :
    eval z (shiftPol c f) = eval (z + c) f := by
  change _ = eval (fun i => z i + c i) f
  simpa using aeval_shiftPol c f z

lemma dPol_shiftPol [Fintype ι] (c : ι → ℂ) (f : MvPolynomial ι ℂ) (z v : ι → ℂ) :
    dPol (shiftPol c f) z v = dPol f (z + c) v := by
  induction f using MvPolynomial.induction_on with
  | C => rw [shiftPol_C, dPol_C, dPol_C]
  | add f g hf hg => rw [map_add, dPol_add, hf, hg, dPol_add]
  | mul_X f i hf =>
    rw [map_mul, dPol_mul, eval_shiftPol, eval_shiftPol, hf, shiftPol_X, dPol_add,
      dPol_X, dPol_C, add_zero, dPol_mul, dPol_X]

lemma dPol_sum [Fintype ι] {α : Type*} (s : Finset α) (f : α → MvPolynomial ι ℂ)
    (z v : ι → ℂ) :
    dPol (∑ a ∈ s, f a) z v = ∑ a ∈ s, dPol (f a) z v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dPol_zero]
  | @insert a s ha hs => rw [Finset.sum_insert ha, Finset.sum_insert ha, dPol_add, hs]

lemma dPol_zero_single [Fintype ι] [DecidableEq ι] (f : MvPolynomial ι ℂ) (j : ι) :
    dPol f 0 (Pi.single j 1) = f.coeff (Finsupp.single j 1) := by
  simp [dPol_apply, Pi.single_apply, eval_zero]
  change AddMonoidAlgebra.coeff _ 0 = _
  rw [coeff_pderiv]
  simp

end

namespace AV.Params
variable {X : AV}
open MvPolynomial

/-- Square equations for implicit solution in identity chart coordinates,
shifted by `x`. -/
structure System (p : X.Params) (x : X) where
  q : X.ι → MvPolynomial X.ι ℂ
  A : X.ι → Fin X.g → ℂ
  chart : X.coord x X.den ≠ 0
  jac : ∀ i v, dPol (q i) 0 v = v i
  eqn : ∀ i y, X.coord y X.den ≠ 0 →
    (q i).eval (X.aff y X.den - X.aff x X.den) =
      ∑ a, A i a * (p.eval y a - p.eval x a)

namespace System
variable {p : X.Params} {x : X} (S : p.System x)

lemma eval_zero (i : X.ι) : (S.q i).eval 0 = 0 := by simpa using S.eqn i x S.chart

lemma coeff_linear (i j : X.ι) :
    (S.q i).coeff (Finsupp.single j 1) = if i = j then 1 else 0 := by
  rw [← dPol_zero_single, S.jac, Pi.single_apply]

end System

lemma eval_eq (p : X.Params) (x : X) (a : Fin X.g) :
    p.eval x a = ∑ j, p.mat a j * X.aff x X.den j := rfl

def linPol (p : X.Params) (a : Fin X.g) : MvPolynomial X.ι ℂ :=
  ∑ j, C (p.mat a j) * MvPolynomial.X j

lemma linPol_eval (p : X.Params) (a : Fin X.g) (z : X.ι → ℂ) :
    (p.linPol a).eval z = p.lin z a := by
  simp [linPol, lin_apply]

lemma dPol_linPol (p : X.Params) (a : Fin X.g) (z v : X.ι → ℂ) :
    dPol (p.linPol a) z v = p.lin v a := by
  simp [linPol, lin_apply, dPol_sum, dPol_mul, dPol_X, dPol_C]

/-- Equation-compatible row, ignoring derivative constraint. -/
def Row (p : X.Params) (x : X) (q : MvPolynomial X.ι ℂ) (A : Fin X.g → ℂ) : Prop :=
  ∀ y, X.coord y X.den ≠ 0 →
    q.eval (X.aff y X.den - X.aff x X.den) =
      ∑ a, A a * (p.eval y a - p.eval x a)

lemma Row.add {p : X.Params} {x : X} {q q' : MvPolynomial X.ι ℂ} {A A' : Fin X.g → ℂ}
    (h : p.Row x q A) (h' : p.Row x q' A') : p.Row x (q+q') (A+A') := by
  intro y hy
  simp [h y hy, h' y hy, add_mul, Finset.sum_add_distrib]

lemma Row.scale {p : X.Params} {x : X} {q : MvPolynomial X.ι ℂ} {A : Fin X.g → ℂ}
    (h : p.Row x q A) (c : ℂ) : p.Row x (C c * q) (c • A) := by
  intro y hy
  simp [h y hy, mul_assoc, Finset.mul_sum]

lemma row_linPol (p : X.Params) (x : X) (a : Fin X.g) :
    p.Row x (p.linPol a) (Pi.single a 1) := by
  intro y _
  rw [linPol_eval, map_sub, Pi.sub_apply]
  simp only [Pi.single_apply]
  simp
  rfl

lemma row_separates {p : X.Params} {x : X} (hx : p.Reg x) (v : X.ι → ℂ)
    (h : ∀ q A, p.Row x q A → dPol q 0 v = 0) : v = 0 := by
  apply hx.2
  · rw [X.mem_tangent_aff hx.1]
    constructor
    · have hr : p.Row x (MvPolynomial.X X.den) 0 := by
        intro y hy
        simp [PV.aff, hx.1, hy]
      simpa [dPol_X] using h _ _ hr
    · intro d f hf hv
      have hr : p.Row x (shiftPol (X.aff x X.den) f) 0 := by
        intro y _
        rw [eval_shiftPol, sub_add_cancel, X.eval_aff_eq_zero hf hv]
        simp
      simpa [dPol_shiftPol] using h _ _ hr
  · intro a
    simpa only [dPol_linPol, lin_apply] using h _ _ (p.row_linPol x a)

theorem nonempty_system {p : X.Params} {x : X} (hx : p.Reg x) : Nonempty (p.System x) := by
  let s : Set ((X.ι → ℂ) →ₗ[ℂ] ℂ) :=
    {D | ∃ q A, p.Row x q A ∧ ∀ v, dPol q 0 v = D v}
  have hs : Submodule.span ℂ s = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro z hz
    by_contra! h
    exact hz (row_separates hx z fun q A hr => h (dPol q 0) ⟨q,A,hr,fun _ => rfl⟩)
  have hall (D) : D ∈ s := by
    have hd : D ∈ Submodule.span ℂ s := hs.symm ▸ Submodule.mem_top
    induction hd using Submodule.span_induction with
    | mem D h => exact h
    | zero => exact ⟨0, 0, by simp [Row], by simp [dPol_zero]⟩
    | add _ _ _ _ h₁ h₂ =>
      obtain ⟨q, A, hr, he⟩ := h₁
      obtain ⟨q', A', hr', he'⟩ := h₂
      exact ⟨_, _, hr.add hr', by simp [dPol_add, he, he']⟩
    | smul c _ _ h =>
      obtain ⟨q, A, hr, he⟩ := h
      exact ⟨_, _, hr.scale c, by simp [dPol_mul, dPol_C, he]⟩
  have each (i : X.ι) : ∃ q A, p.Row x q A ∧ ∀ v, dPol q 0 v = v i :=
    hall (LinearMap.proj i)
  choose q A hr he using each
  exact ⟨⟨q, A, hx.1, he, hr⟩⟩

end AV.Params
end SAV
