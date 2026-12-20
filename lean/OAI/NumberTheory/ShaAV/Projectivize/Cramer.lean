module

public import OAI.NumberTheory.ShaAV.Projectivize.FracAt
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Passing to coordinates of a finite field extension
-/

namespace SAV.Projectivize.FracAt

open Module Filter

variable {X R F I : Type*} [CommRing R] [Field F] [Fintype I]
  {φ : R →+* X → F} {l : Filter X} {x : X}

private lemma det [DecidableEq I] {A : X → Matrix I I F}
    (h : ∀ i j, FracAt φ x l (fun y => A y i j)) :
    FracAt φ x l (fun y => (A y).det) := by
  let S : Subring (X → F) :=
    { carrier := {f | FracAt φ x l f}
      zero_mem' := zero
      one_mem' := one
      add_mem' := add
      mul_mem' := mul
      neg_mem' := fun hf => by simpa using mul (base (-1)) hf }
  let M : Matrix I I S := Matrix.of fun i j => ⟨_, h i j⟩
  suffices (fun y => (A y).det) = M.det.val by rw [this]; exact M.det.property
  funext y
  exact (((Pi.evalRingHom (fun _ : X => F) y).comp S.subtype).map_det M).symm

private lemma cramer [DecidableEq I] (hx : pure x ≤ l) {A : X → Matrix I I F}
    {v w : X → I → F}
    (hA : ∀ i j, FracAt φ x l (fun y => A y i j)) (hd : (A x).det ≠ 0)
    (hw : ∀ i, FracAt φ x l (fun y => w y i))
    (he : ∀ᶠ y in l, (A y).mulVec (v y) = w y)
    (i) : FracAt φ x l (fun y => v y i) := by
  have h : FracAt φ x l (fun y => ((A y).updateCol i (w y)).det) := by
    refine det (A := fun y => (A y).updateCol i (w y)) (fun j k => ?_)
    by_cases e : k = i
    · simpa only [e, Matrix.updateCol_self] using hw j
    · simpa only [Matrix.updateCol_ne e] using hA j k
  apply cancel hx (det hA) hd
  refine h.congr ?_
  filter_upwards [he] with y e
  rw [← Matrix.cramer_apply, ← e, Matrix.cramer_eq_adjugate_mulVec,
      Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

/-- Given a quotient in an extension field, the coordinates stay representable
by fractions if the numerator and denominator coordinates are (also after
multiplication by constants). -/
public lemma field_cramer {K : Type*} [Field K] [Algebra F K] (b : Basis I F K)
    (hx : pure x ≤ l) {f g r : X → K}
    (hg : ∀ i a, FracAt φ x l (fun y => b.coord i (g y * a))) (hn : g x ≠ 0)
    (hr : ∀ i a, FracAt φ x l (fun y => b.coord i (r y * a)))
    (he : ∀ᶠ y in l, g y * f y = r y) (i) :
    FracAt φ x l (fun y => b.coord i (f y)) := by
  classical
  let A (y : X) : Matrix I I F :=
    Matrix.of fun i j => b.coord i (g y * ((g x)⁻¹ * b j))
  have h : A x = 1 := by
    ext i j
    simp only [A, Matrix.of_apply, ← mul_assoc, mul_inv_cancel₀ hn, one_mul, Basis.coord_apply,
      Basis.repr_self_apply, Matrix.one_apply]
    rw [eq_comm (a := j)]
  refine cramer hx (A := A) (v := fun y i => b.repr (f y) i) (w := fun y i =>
    b.coord i (r y * (g x)⁻¹)) (fun i j => hg i _) (by simp [h]) (fun i => hr i _) ?_ i
  filter_upwards [he] with y e
  funext k
  change ∑ j, b.coord k (g y * ((g x)⁻¹ * b j)) * b.repr (f y) j = _
  have eq : r y * (g x)⁻¹ = g y * ((g x)⁻¹ * ∑ j, b.repr (f y) j • b j) := by
    rw [Basis.sum_repr, ← e]
    ac_rfl
  rw [eq, Finset.mul_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, mul_smul_comm, map_smul, smul_eq_mul, mul_comm]

end SAV.Projectivize.FracAt
