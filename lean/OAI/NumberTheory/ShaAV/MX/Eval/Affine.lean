module

public import OAI.NumberTheory.ShaAV.MX.Eval.Formula

/-!
# Affine evaluation of atoms

We rewrite the evaluation in well-conditioned affine coordinates chosen
upstairs and downstairs. A scalar transition appears due to pulling back
the downstairs frame. For bounds we need its reciprocal, which we can
compute by iteration carrying along well-conditioned frames.
-/

@[expose] public section
noncomputable section

namespace SAV.MX

open MvPowerSeries hiding X

variable {σ : Type*}

lemma series_inv_mul (F G : MvPowerSeries σ ℂ) : (F * G)⁻¹ = F⁻¹ * G⁻¹ := by
  rw [MvPowerSeries.mul_inv_rev, mul_comm]

lemma series_inv_pow (F : MvPowerSeries σ ℂ) (n : ℕ) :
    (F ^ n)⁻¹ = F⁻¹ ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, series_inv_mul, ih]

variable {X : AV}

/-- Transition for the pullback of a downstairs coordinate frame (`j`)
in terms of the upstairs coordinate frame (`i`). -/
def transition (t : X.Arc σ) (i j : X.ι) (l : ℕ) : MvPowerSeries σ ℂ :=
  (t.coord i)⁻¹ ^ (4 ^ l) *
    (t.normer (2 ^ l) * ((2 ^ l : ℕ) • t).coord j)

/-- Pole hyperplane in affine coordinates. -/
def affinePole (b : X.ι → ℂ) (t : X.Arc σ) (i : X.ι) : MvPowerSeries σ ℂ :=
  ∑ j, C (b j) * t.aff i j

variable (b : X.ι → ℂ) (t : X.Arc σ) {i j : X.ι}

lemma affinePole_eq (hi : X.coord t.base i ≠ 0) :
    affinePole b t i * t.coord i = ∑ j, C (b j) * t.coord j := by
  rw [affinePole, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc, t.aff_mul_coord hi]

private lemma affine_word (i) {d m e : ℕ} (hd : d = e*m)
    (f p : MvPowerSeries σ ℂ) (he : p * t.coord i ^ e = f)
    (a : Fin d → X.ι) :
    (∏ r, t.coord (a r)) * f⁻¹ ^ m =
      (∏ r, t.aff i (a r)) * p⁻¹ ^ m := by
  subst d
  simp only [PV.Inf.aff, series_inverse, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [← he, series_inv_mul, series_inv_pow, pow_mul, mul_pow]
  ring

lemma transition_mul (hi : X.coord t.base i ≠ 0) (j) (l) :
    transition t i j l * t.coord i ^ (4 ^ l) =
      t.normer (2 ^ l) * ((2 ^ l : ℕ) • t).coord j := by
  rw [mul_comm, transition, ← mul_assoc, ← mul_pow, series_cancel (t.unit_coord hi),
    one_pow, one_mul]

variable [X.Standard]

lemma frameEval_affine (l m n : ℕ)
    (hi : X.coord t.base i ≠ 0) (hj : X.coord ((2 ^ l : ℕ) • t).base j ≠ 0)
    (a : Atom X l m n) :
    frameEval X b l (m+n) t (atom X l m n a) =
      ((∏ r, t.aff i (a.1 r)) *
        ((affinePole b ((2 ^ l : ℕ) • t) j)⁻¹ * (transition t i j l)⁻¹) ^ m) *
      ((∏ r, ((2 ^ l : ℕ) • t).aff j (a.2 r)) *
        (affinePole b ((2 ^ l : ℕ) • t) j)⁻¹ ^ n) := by
  rw [frameEval_atom, ← series_inv_mul]
  refine congrArg₂ (· * ·) (affine_word _ _ rfl _ _ ?_ _)
    (affine_word _ _ (one_mul n).symm _ _ ?_ _)
  · rw [mul_assoc, transition_mul t hi, mul_left_comm, affinePole_eq _ _ hj, form_frame]
  · rw [pow_one, affinePole_eq _ _ hj]

lemma transition_zero (hi : X.coord t.base i ≠ 0) :
    transition t i i 0 = 1 := by
  have h : t.normer 1 = 1 := by
    apply (t.unit_normer 1).mul_left_cancel
    simpa using (t.normer_mul 1 1).symm
  rw [transition, pow_zero, pow_one, pow_zero, h, pow_zero, one_smul, one_mul,
    mul_comm, series_cancel (t.unit_coord hi)]

lemma transition_one (i j) :
    transition t i j 1 = MvPolynomial.aeval (t.aff i) (X.dup j) := by
  simp only [transition, pow_one]
  rw [t.aeval_aff (X.dup_homogeneous j), series_inverse, t.dup_eval]

lemma transition_succ (l : ℕ)
    (hi : X.coord t.base i ≠ 0) (hj : X.coord ((2 ^ l : ℕ) • t).base j ≠ 0)
    (k : X.ι) :
    transition t i k (l+1) =
      transition t i j l ^ 4 * transition ((2 ^ l : ℕ) • t) j k 1 := by
  apply ((t.unit_coord hi).pow (4 ^ (l+1))).mul_right_cancel
  rw [transition_mul t hi, pow_succ' (2:ℤ), pow_succ' (2:ℕ), mul_smul,
    t.normer_mul, zpow_smul]
  conv_rhs =>
    rw [pow_succ 4, pow_mul, mul_right_comm, ← mul_pow, transition_mul t hi,
      mul_pow, mul_assoc, mul_comm (_ ^ 4) (transition _ _ _ _)]
  have he := transition_mul _ hj k 1
  simp only [pow_one] at he
  rw [he, mul_comm _ (_ ^ ((2 : ℤ).natAbs ^ 2)), mul_assoc]
  rfl

end SAV.MX
