module

public import OAI.NumberTheory.Transcendence.MumfordTate.B.Setup
public import OAI.NumberTheory.Transcendence.MumfordTate.B.Epsilon
public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Defs

import OAI.NumberTheory.Transcendence.MatrixApprox.PiKronecker
import OAI.NumberTheory.Transcendence.Shared.PolyAction.Basic
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Grid interpolation for coefficient packets

One powers axis (ε) times an ordinary total-degree polynomial space;
ancillary labels Y along for the ride. Evaluation splits on either side
depending on widths. No norm dependence is asserted (the ε spacing can
be arbitrary).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.B
open PolyAction
open scoped Kronecker

/-- ε length e, free degree d. -/
abbrev Pack (U Y : Type) (e d : ℕ) :=
  Fin e × Mon U d × Y

/-- Evaluate both axes at a point. -/
def endCap (Y : Type) [DecidableEq Y]
    {U R : Type} [CommSemiring R] (e d : ℕ) (u : U → R) (ε : R) :
    Matrix Y (Pack U Y e d) R :=
  Matrix.of fun y p => if y = p.2.2 then ε ^ p.1.val * evalVec d u p.2.1 else 0

variable {U Y R S : Type} {e d : ℕ} [DecidableEq Y]

section
variable [CommSemiring R]

lemma endCap_factor [Finite U] [DecidableEq U] [Fintype Y] (u : U → R) (ε : R) :
    endCap Y e d u ε =
      cap Y (evalVec d u) * cap (Mon U d × Y) (Eps.powers e ε) := by
  ext
  rw [mul_cap]
  simp [cap, endCap, Eps.powers, mul_comm]

lemma map_endCap [CommSemiring S] (f : R →+* S) (u : U → R) (ε : R) :
    (endCap Y e d u ε).map f = endCap Y e d (f ∘ u) (f ε) := by
  ext
  simp [endCap, evalVec_eq, map_monoEval, apply_ite f, Function.comp_def]

end

variable (U Y e d) in
/-- Evaluation at all grid points. -/
def gridEval (k : ℕ) (σ : ℂ) : Matrix (Grid U k × Y) (Pack U Y e d) ℂ :=
  Matrix.of fun i =>
    endCap Y e d (fun j => ↑(i.1.2 j).val) (σ * i.1.1.val) i.2

open MatrixApprox

private def rowTensor (k : ℕ) (σ : ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.vandermonde fun i => σ * i.val

private lemma rowUnit {k : ℕ} {σ : ℂ} (hs : σ ≠ 0) : IsUnit (rowTensor k σ) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, rowTensor, Matrix.det_vandermonde_ne_zero_iff]
  intro i j h
  have := mul_left_cancel₀ hs h
  exact Fin.ext (by exact_mod_cast this)

private lemma tensorUnit {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A : Matrix I I ℂ} {C : Matrix J J ℂ} (ha : IsUnit A) (hc : IsUnit C) :
    IsUnit (A ⊗ₖ C) := by
  rw [Matrix.isUnit_iff_isUnit_det] at ha hc ⊢
  rw [Matrix.det_kronecker]
  exact (ha.pow _).mul (hc.pow _)

variable [Fintype U] {k : ℕ} {σ : ℂ}

variable (U Y) in
private def cube (k : ℕ) (σ : ℂ) : Matrix (Grid U k × Y) (Grid U k × Y) ℂ :=
  (rowTensor k σ ⊗ₖ piKronecker fun _ => rowTensor k 1) ⊗ₖ 1

private lemma column_eq (i j : Grid U k × Y) (p : Pack U Y e d)
    (he : p.1.val = j.1.1.val)
    (hd : ∀ u, p.2.1.val u = (j.1.2 u).val) (hy : p.2.2 = j.2) :
    gridEval U Y e d k σ i p = cube U Y k σ i j := by
  simp [cube, gridEval, endCap, rowTensor, Matrix.vandermonde_apply, piKronecker_apply,
    Matrix.one_apply, evalVec_eq, monoEval_prod, he, hd, hy]

variable [DecidableEq U] [Fintype Y]

private lemma cubeUnit (hs : σ ≠ 0) : IsUnit (cube U Y k σ) :=
  tensorUnit (tensorUnit (rowUnit hs) (isUnit_piKronecker (fun _ => rowUnit one_ne_zero))) isUnit_one

lemma gridEval_left (hs : σ ≠ 0) (he : e ≤ k) (hd : d < k) :
    ∃ L : Matrix (Pack U Y e d) (Grid U k × Y) ℂ, L * gridEval U Y e d k σ = 1 := by
  let f (p : Pack U Y e d) : Grid U k × Y :=
    ((p.1.castLE he, fun u => ⟨p.2.1.val u, lt_of_le_of_lt (p.2.1.apply_le u) hd⟩), p.2.2)
  have hf : Function.Injective f := by
    intro p q h
    ext
    · exact congrArg (fun j => j.1.1.val) h
    · rename_i u
      exact congrArg (fun j => (j.1.2 u).val) h
    · exact congrArg (fun j : Grid U k × Y => j.2) h
  have h : gridEval U Y e d k σ = (cube U Y k σ).submatrix id f :=
    Matrix.ext fun i p => column_eq i (f p) p rfl (fun _ => rfl) rfl
  rw [h]
  obtain ⟨V,hV⟩ := (cubeUnit (U := U) (Y := Y) (k := k) hs).exists_left_inv
  refine ⟨V.submatrix f id, ?_⟩
  rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, hV, Matrix.submatrix_one _ hf]

lemma gridEval_right (hs : σ ≠ 0) (he : k ≤ e) (hd : Fintype.card U * k ≤ d) :
    ∃ R : Matrix (Pack U Y e d) (Grid U k × Y) ℂ, gridEval U Y e d k σ * R = 1 := by
  let m (j : U → Fin k) : U →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun u => (j u).val
  have hm (j) : (m j).degree ≤ d := by
    rw [Finsupp.degree_eq_sum]
    calc
      _ ≤ ∑ _u : U, k := Finset.sum_le_sum (fun u _ => (j u).isLt.le)
      _ ≤ d := by simpa using hd
  let f (j : Grid U k × Y) : Pack U Y e d :=
    (j.1.1.castLE he, ⟨m j.1.2, hm _⟩, j.2)
  let E : Matrix (Pack U Y e d) (Grid U k × Y) ℂ :=
    Matrix.of fun p j => if p = f j then 1 else 0
  have hE : gridEval U Y e d k σ * E = cube U Y k σ := by
    ext i j
    simpa [Matrix.mul_apply, E] using
      column_eq (σ := σ) i j (f j) rfl (fun _ => rfl) rfl
  obtain ⟨V,hV⟩ := (cubeUnit (U := U) (Y := Y) (k := k) hs).exists_right_inv
  exact ⟨E * V, by rw [← Matrix.mul_assoc, hE, hV]⟩

end OAI.NumberTheory.Transcendence.MumfordTate.B
