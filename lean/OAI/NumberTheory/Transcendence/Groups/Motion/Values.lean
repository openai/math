module

public import OAI.NumberTheory.Transcendence.Groups.Group.Equations
public import OAI.NumberTheory.Transcendence.Groups.Motion.Basic

/-!
# Testing GL loci with value coordinates only

Clear powers of determinant.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix
open MvPolynomial (aeval X C)

variable {n : Type} [DecidableEq n] [Fintype n] {R : Type*} [CommRing R]

theorem clear_glEntries (f : MvPolynomial (Bool × n × n) R) :
    ∃ d : ℕ, ∃ F : MvPolynomial (n × n) R,
      ∀ {S : Type*} [CommRing S] [Algebra R S] (g : GL n S),
        aeval (glValues g) F = g.val.det ^ d * aeval (glEntries g) f := by
  let M := mvPolynomialX n n R
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, by simp⟩
  | add f k ih jh =>
    obtain ⟨d, F, hF⟩ := ih
    obtain ⟨e, H, hH⟩ := jh
    refine ⟨d + e, M.det ^ e * F + M.det ^ d * H, ?_⟩
    intro S _ _ g
    have : (aeval (glValues g)).mapMatrix M = g.val := mvPolynomialX_mapMatrix_aeval ..
    simp only [map_add, map_mul, map_pow, AlgHom.map_det, this, hF, hH, pow_add]
    ring
  | mul_X f idx ih =>
    obtain ⟨d, F, hF⟩ := ih
    rcases idx with ⟨_ | _, i, j⟩
    · refine ⟨d, F * X (i,j), ?_⟩
      simp only [map_mul, hF, MvPolynomial.aeval_X, mul_assoc]
      intros; rfl
    refine ⟨d + 1, F * (adjugate M) i j, ?_⟩
    intro S _ _ g
    have hm : (aeval (glValues g)).mapMatrix M = g.val := mvPolynomialX_mapMatrix_aeval ..

    have hadj : (aeval (glValues g)).mapMatrix (adjugate M) =
        g.val.det • (g⁻¹).val := by
      rw [AlgHom.map_adjugate, hm]
      apply g.isUnit.mul_left_cancel
      rw [mul_adjugate, Matrix.mul_smul, Units.mul_inv]
    have ha : aeval (glValues g) ((adjugate M) i j) =
        g.val.det * (g⁻¹).val i j :=
      congrArg (fun A => A i j) hadj
    rw [map_mul, map_mul, ha, hF, MvPolynomial.aeval_X, glEntries_true, pow_succ]
    ring

theorem mem_zClosureOver_of_glValues {K : Type} [Field K] [Algebra K ℂ]
    {s : Set (GL n ℂ)} {g : GL n ℂ}
    (h : ∀ F : MvPolynomial (n × n) K,
      (∀ x ∈ s, aeval (glValues x) F = 0) →
      aeval (glValues g) F = 0) :
    g ∈ zClosureOver K s := by
  rw [mem_zClosureOver_iff_GLRelations]
  intro f hf
  obtain ⟨d, F, hF⟩ := clear_glEntries f
  have hzero := h F (fun x hx => by rw [hF, mem_GLRelations.mp hf x hx, mul_zero])
  rw [hF, mul_eq_zero] at hzero
  exact hzero.resolve_left (pow_ne_zero _ g.det.ne_zero)

end OAI.NumberTheory.Transcendence.Groups
