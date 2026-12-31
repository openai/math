module

public import OAI.NumberTheory.Langlands.CompactURep
public import OAI.NumberTheory.Langlands.SU2SymmetricPowers
import OAI.NumberTheory.Langlands.FRep.Basic
import OAI.NumberTheory.Langlands.UOpsBasic
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion
import OAI.NumberTheory.Langlands.UDual.Schur
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Unitary dual of SU(2)

Every continuous irreducible is a symmetric power. We have irreducibility
from explicit algebra, and completeness follows since the characters are
Chebyshev polynomials of the second kind and thus span a dense subspace of
the continuous functions of trace.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.SU2

open MeasureTheory.Langlands
open scoped ComplexConjugate
open _root_.MeasureTheory

public theorem unitary_sym (n : ℕ) : (sym n).UNITARY :=
  (isContinuous_sym n).unitary

/-- Irreducible class with highest weight n. -/
public def irrep (n : ℕ) : UDual SU2 :=
  ⟨(sym n).ucl (unitary_sym n), ((sym n).simple_ucl _).mpr (simple_sym n)⟩

public theorem irrep_iso (n : ℕ) : (irrep n).rep.Iso (sym n) :=
  (sym n).ucl_iso (unitary_sym _)

@[simp] public theorem irrep_dim (n : ℕ) : (irrep n).dim = n + 1 :=
  (irrep n).urep.dim_rep.symm.trans ((irrep_iso n).dim.trans (dim_sym n))

public theorem irrep_char (n : ℕ) : (irrep n).char = (sym n).char :=
  (irrep n).urep.char_rep.symm.trans (irrep_iso n).char

private lemma torus_first (n : ℕ) (z : Circle) :
    (sym (n+1)).char (torus z) =
    (z : ℂ) ^ (n+1) + (z : ℂ)⁻¹ * (sym n).char (torus z) := by
  rw [char_sym_torus, char_sym_torus, Fin.sum_univ_succ, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [show ((n+1 : ℕ) : ℤ) - 2 * j.succ.val = -1 + ((n : ℤ) - 2 * j.val) by
      rw [Fin.val_succ]; omega,
    zpow_add₀ z.coe_ne_zero, zpow_neg, zpow_one]

private lemma twice_re (z : Circle) :
    2 * (↑(torus z).re : ℂ) = z + (z : ℂ)⁻¹ := by
  rw [← Circle.coe_inv, Circle.coe_inv_eq_conj]
  apply Complex.ext <;> simp [two_mul]

@[simp] public theorem char_sym_zero (u : SU2) : (sym 0).char u = 1 := by
  obtain ⟨z, hz⟩ := u.exists_torus
  obtain ⟨a, rfl⟩ := isConj_iff.mp hz
  simp [FRep.char_conj, char_sym_torus]

public theorem char_sym_one (u : SU2) :
    (sym 1).char u = 2 * u.re := by
  obtain ⟨z, hz⟩ := u.exists_torus
  obtain ⟨a, rfl⟩ := isConj_iff.mp hz
  rw [FRep.char_conj, re_conj, twice_re]
  simpa using torus_first 0 z

public theorem char_sym_step (n : ℕ) (u : SU2) :
    (2 * u.re : ℂ) * (sym (n+1)).char u =
    (sym (n+2)).char u + (sym n).char u := by
  obtain ⟨z, hz⟩ := u.exists_torus
  obtain ⟨a, rfl⟩ := isConj_iff.mp hz
  simp only [FRep.char_conj, re_conj]
  rw [twice_re, torus_first (n+1), torus_first n]
  field_simp
  ring

public theorem real_char (X : URep SU2) (u : SU2) :
    conj (X.char u) = X.char u := by
  obtain ⟨a, ha⟩ := isConj_iff.mp u.isConj_inv
  rw [← X.char_inv, ← ha, X.char_conj]

public theorem continuous_char_sym (n : ℕ) : Continuous (sym n).char := by
  rw [← irrep_char]
  exact (irrep n).urep.continuous_char

private def V := Submodule.span ℂ (Set.range fun n => (sym n).char)

private lemma mem_V (n : ℕ) : (sym n).char ∈ V :=
  Submodule.subset_span (Set.mem_range_self n)

private lemma mul_re_mem_V {f : SU2 → ℂ} (hf : f ∈ V) :
    (fun u => (u.re : ℂ) * f u) ∈ V := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨n, rfl⟩ := h
    cases n with
    | zero =>
      convert V.smul_mem (2⁻¹ : ℂ) (mem_V 1) using 1
      ext u : 1
      simp only [Pi.smul_apply, smul_eq_mul, char_sym_one, char_sym_zero]
      ring
    | succ n =>
      convert V.smul_mem (2⁻¹ : ℂ) (V.add_mem (mem_V (n+2)) (mem_V n)) using 1
      ext u : 1
      rw [Pi.smul_apply, smul_eq_mul, Pi.add_apply, ← char_sym_step]
      ring
  | zero =>
    simp only [Pi.zero_apply, mul_zero]
    exact V.zero_mem
  | add _ _ _ _ ih jh =>
    simp only [Pi.add_apply, mul_add]
    exact V.add_mem ih jh
  | smul c _ _ ih =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (b := c)]
    exact V.smul_mem c ih

private lemma poly_mem_V (p : Polynomial ℝ) :
    (fun u => Complex.ofReal (p.eval u.re)) ∈ V := by
  induction p using Polynomial.induction_on with
  | C c =>
    convert V.smul_mem (c : ℂ) (mem_V 0) using 1
    ext u : 1
    simp
  | add p q hp hq =>
    simp only [Polynomial.eval_add, Complex.ofReal_add]
    exact V.add_mem hp hq
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc, mul_comm]
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Complex.ofReal_mul] at ih ⊢
    exact mul_re_mem_V ih

private lemma approx_char (X : URep SU2) {ε : ℝ} (hε : 0 < ε) :
    ∃ f ∈ V, ∀ u, ‖f u - X.char u‖ ≤ ε := by
  let g : ℝ → ℝ := fun x => (X.char (torus (Circle.exp (Real.arccos x)))).re
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 g
    (Complex.continuous_re.comp (X.continuous_char.comp (torus.continuous.comp
      (Circle.exp.continuous.comp Real.continuous_arccos)))).continuousOn ε hε
  refine ⟨_, poly_mem_V p, fun u => ?_⟩
  have he : g u.re = (X.char u).re := by
    obtain ⟨a, ha⟩ := isConj_iff.mp u.arccos_isConj
    exact congrArg Complex.re ((X.char_conj ..).symm.trans (congrArg X.char ha))
  have hc : ↑(g u.re) = X.char u := by
    rw [he]
    exact (Complex.conj_eq_iff_re.mp (real_char X u))
  rw [← hc, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact (hp u.re ⟨u.neg_le_re, u.re_le⟩).le

private lemma orthog (X : UDual SU2) (hne : ∀ n, irrep n ≠ X)
    {f : SU2 → ℂ} (hf : f ∈ V) :
    Integrable (fun u => f u * conj (X.char u)) (haarProb SU2) ∧
    ∫ u, f u * conj (X.char u) ∂haarProb SU2 = 0 := by
  classical
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨n, rfl⟩ := h
    refine ⟨((continuous_char_sym n).mul (Complex.continuous_conj.comp
      X.urep.continuous_char)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _), ?_⟩
    dsimp only
    rw [← irrep_char, UDual.char_orthonormal, ite_eq_right (hne n)]
  | zero => simp
  | add _ _ _ _ ih jh =>
    simp only [Pi.add_apply, add_mul]
    exact ⟨ih.1.add jh.1, by rw [integral_add ih.1 jh.1, ih.2, jh.2, add_zero]⟩
  | smul c _ _ ih =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact ⟨ih.1.const_mul _, by rw [integral_const_mul, ih.2, mul_zero]⟩

public theorem irrep_surjective : Function.Surjective irrep := by
  classical
  intro X
  by_contra! hne
  have hd : (0 : ℝ) < X.dim := by exact_mod_cast X.dim_pos
  obtain ⟨f, hf, he⟩ := approx_char X.urep (div_pos (by norm_num : (0 : ℝ) < 1/2) hd)
  have hbound (u : SU2) :
      ‖f u * conj (X.char u) - X.char u * conj (X.char u)‖ ≤ 1/2 := by
    rw [← sub_mul, norm_mul, Complex.norm_conj]
    exact (mul_le_mul (he u) (X.urep.norm_char_le u) (norm_nonneg _)
      (by positivity)).trans (div_mul_cancel₀ _ hd.ne').le
  obtain ⟨hi, hz⟩ := orthog X hne hf
  have hiX : Integrable (fun u => X.char u * conj (X.char u)) (haarProb SU2) :=
    (X.urep.continuous_char.mul (Complex.continuous_conj.comp X.urep.continuous_char)
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := norm_integral_le_of_norm_le_const (μ := haarProb SU2)
    (Filter.Eventually.of_forall hbound)
  rw [integral_sub hi hiX, hz, X.char_orthonormal, ite_eq_left rfl] at h
  norm_num at h

public theorem irrep_injective : Function.Injective irrep := by
  intro i j h
  simpa using congrArg UDual.dim h

@[expose] public def equivUDual : ℕ ≃ UDual SU2 :=
  Equiv.ofBijective irrep ⟨irrep_injective, irrep_surjective⟩

/-- Every continuous simple representation is a symmetric power. -/
public theorem exists_sym (X : FRep ℂ SU2) (hc : X.IsContinuous) (hs : X.Simple) :
    ∃! n, X.Iso (sym n) := by
  let Y : UDual SU2 := ⟨X.ucl hc.unitary, (X.simple_ucl _).mpr hs⟩
  obtain ⟨n, hn⟩ := irrep_surjective Y
  have h : X.Iso (sym n) := by
    apply FRep.Iso.trans _ (irrep_iso n)
    rw [hn]
    exact (X.ucl_iso hc.unitary).symm
  refine ⟨n, h, fun i hi => ?_⟩
  simpa using (FRep.Iso.dim ((FRep.Iso.symm hi).trans h))

end OAI.NumberTheory.Langlands.SU2
