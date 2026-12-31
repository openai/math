module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Axle.Mill

/-!
# Propagation of matrix identities by horizontal Taylor expansion
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open  OAI.ArithmeticGeometry.Langlands.FF Filter Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Axle

open Polynomial Matrix ArithmeticGeometry.Langlands.PlusSt ArithmeticGeometry.Langlands.PlusSt
open Spindle Paint Disc

variable {p : ℕ} [Fact p.Prime] [Theory]

namespace Mill

variable {I : Type}[Fintype I][DecidableEq I] {k : ℕ} (M : Mill p I k)
variable {R : Type}[CommRing R][Algebra ℚ_[p] R] (f : Poly p →ₐ[ℚ_[p]] R)

private def path : Poly p →ₐ[ℚ_[p]] R[X] :=
  aevalTower (CAlgHom.comp (f.comp (coeffIncl p))) (X + C (f X))

private lemma path_C (x) : path f (C x) = C (f (C x)) := by rw [path, aevalTower_C]; rfl
private lemma path_X : path f X = X + C (f X) := aevalTower_X _ _

def Shift (g : Poly p →ₐ[ℚ_[p]] R) (z : R) : Prop :=
  (∀ x, g (C x) = f (C x)) ∧ g X = z + f X

private lemma finish {g z} (h : Shift f g z) (P) :
    (path f P).eval z = g P := by
  induction P using Polynomial.induction_on' with
  | add _ _ a b => simp only [_root_.map_add, eval_add, a, b]
  | monomial =>
    simp only [← C_mul_X_pow_eq_monomial, _root_.map_mul, _root_.map_pow, path_C, path_X,
      eval_mul, eval_C, eval_pow, eval_add, eval_X, h.1, h.2]

private lemma derive (P) :
    derivative (path f P) = path f (derivative P) := by
  induction P using Polynomial.induction_on with
  | C => simp [path_C]
  | add _ _ a b => simp only [_root_.map_add, a, b]
  | monomial _ _ ih =>
    rw [pow_succ, ← mul_assoc, _root_.map_mul, derivative_mul, ih, derivative_mul, path_X]
    simp [path_X]

private def layer (n : ℕ) : Matrix I I R := M.blade.map fun P => (path f P).coeff n

private lemma base : M.layer f 0 = M.blade.map f := by
  refine Matrix.ext fun i j => ?_
  change (path f _).coeff 0 = _
  rw [coeff_zero_eq_eval_zero, finish f (show Shift f f 0 from ⟨fun _ => rfl, (zero_add _).symm⟩)]
  rfl

private lemma next (n : ℕ) :
    (n + 1 : R) • M.layer f (n + 1) = -(M.layer f n * M.mon.map (algebraMap _ _)) := by
  refine Matrix.ext fun i j => ?_
  have d := congrArg (fun Z => Z i j) M.diff
  change derivative (M.blade i j) = -(M.blade * M.mon.map (algebraMap _ (Poly p))) i j at d
  change (n + 1 : R) * (path f (M.blade i j)).coeff (n + 1) = _
  rw [mul_comm, ← coeff_derivative, derive, d, mul_apply]
  simp only [_root_.map_neg, _root_.map_sum, _root_.map_mul, Matrix.map_apply,
    AlgHom.commutes, coeff_neg, finsetSum_coeff, Matrix.neg_apply, mul_apply]

  congr 1
  exact Finset.sum_congr rfl fun l _ => coeff_mul_C _ _ _

variable {f}

lemma propagate {g f' g' : Poly p →ₐ[ℚ_[p]] R} {z}
    (s : Shift f f' z) (t : Shift g g' z)
    {A B : Matrix I I R} (e : A * M.blade.map f = B * M.blade.map g) :
    A * M.blade.map f' = B * M.blade.map g' := by
  have all (n) : A * M.layer f n = B * M.layer g n := by
    induction n with
    | zero => rwa [base, base]
    | succ n ih =>
      have u : IsUnit (n + 1 : R) := by
        simpa using (isUnit_iff_ne_zero.mpr (show (n + 1 : ℚ_[p]) ≠ 0 by
          exact_mod_cast Nat.succ_ne_zero n)).map (algebraMap ℚ_[p] R)
      suffices e : (n + 1 : R) • (A * M.layer f (n + 1)) = (n + 1 : R) • (B * M.layer g (n + 1)) by
        exact Matrix.ext fun i j => u.mul_right_inj.mp (congrArg (fun Z => Z i j) e)
      rw [← mul_smul_comm, ← mul_smul_comm _ B, next, next, mul_neg, mul_neg, ← mul_assoc,
        ← mul_assoc B, ih]
  refine Matrix.ext fun i j => ?_
  have path_eq :
     ∑ l, C (A i l)* path f (M.blade l j) = ∑ l, C (B i l) * path g (M.blade l j) := by
    apply Polynomial.ext
    intro n
    simp only [finsetSum_coeff, coeff_C_mul]
    exact congrArg (fun Z => Z i j) (all n)
  have eq := congrArg (eval z) path_eq
  simp only [eval_finsetSum, eval_mul, eval_C, finish _ s, finish _ t] at eq
  exact eq

variable [Theta][Divisors]

lemma at_node {a : ℕ} (ha : 0 < a) {d : Deck} (h : (1 : ℝ) ∈ d) {j : Stroke p} (f : Fleck j) (l : Live a j)
    {A : Matrix I I (Bath p d)} {y : Bath p d}
    (e : A * M.spokes d 1 = y • M.spokes d j) :
    A.map (lens p a h) * M.blade.map (view p a) =
    lens p a h y • (M.blade.map (view p a)).map (stir a j) := by
  have s : Shift ((lens p a h).comp (glance d 1)) (view p a) (pole p a) := by
    constructor
    · intro x
      rw [view_C, AlgHom.comp_apply, glance_C, brush_one, lens_spill]
    · simp [view_X]
  have t : Shift ((lens p a h).comp (glance d j))
     ((stir a j).comp (view p a)) (pole p a) := by
    constructor
    · intro x
      rw [AlgHom.comp_apply, AlgHom.comp_apply, view_C, glance_C,
         ← lens_spill a h, l.lens]
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, view_X, glance_X, stir_pole ha f l h,
         add_comm]
  suffices E : A.map (lens p a h) * M.blade.map (view p a) =
     (lens p a h y • (1 : Matrix I I _)) * M.blade.map ((stir a j).comp (view p a)) by
    rw [smul_mul_assoc, one_mul] at E
    exact E
  apply M.propagate s t
  rw [smul_mul_assoc, one_mul]
  exact (Matrix.map_mul (M := M.spokes d 1)).symm.trans (by rw [e, send_scale]; rfl)

end Mill

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Axle
