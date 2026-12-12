module

public import OAI.NumberTheory.Transcendence.Groups.Structure.Jordan
public import Mathlib.RingTheory.Nilpotent.Exp
public import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.PowerSeries.Log

/-!
# Nilpotent exponential and logarithm

Building on `IsNilpotent.exp`, we also use the inverse finite series log(1+x)
for arbitrary nilpotent x. We do the formal calculations in ℚ⟦X⟧ and then
evaluate. For matrices we bundle exponential with values in GL.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

namespace NilSeries

open PowerSeries

/-! ## Inverse series -/

private theorem log_exp : (log ℚ).subst (exp ℚ - 1) = X :=
  subst_log_exp_sub_one ℚ

private theorem exp_log : (exp ℚ - 1).subst (log ℚ) = X := by
  rw [subst_sub HasSubst.log, subst_exp_log ℚ,
    ← coe_substAlgHom HasSubst.log, map_one, add_sub_cancel_left]

/-! ## Evaluating formal series at a nilpotent -/

variable {A : Type*} [Ring A] [Algebra ℚ A] {a : A}

private theorem exists_hom (h : IsNilpotent a) :
    ∃ f : ℚ⟦X⟧ →ₐ[ℚ] A, f X = a := by
  obtain ⟨m, hm⟩ := h
  have ht (p : Polynomial ℚ) :
      Polynomial.aeval a (trunc (m+2) (p : ℚ⟦X⟧)) = Polynomial.aeval a p := by
    have hd : Polynomial.X ^ (m+2) ∣ trunc (m+2) (p : ℚ⟦X⟧) - p :=
      Polynomial.X_pow_dvd_iff.mpr fun i hi => by simp [coeff_trunc, hi]
    obtain ⟨q, hq⟩ := hd
    rw [← sub_eq_zero, ← map_sub, hq, map_mul, map_pow, Polynomial.aeval_X,
      pow_add, hm, zero_mul, zero_mul]
  let f : ℚ⟦X⟧ →ₐ[ℚ] A := {
    toFun x := Polynomial.aeval a (trunc (m+2) x)
    map_one' := by rw [trunc_one, map_one]
    map_zero' := by rw [map_zero, map_zero]
    map_add' := by intros; rw [map_add, map_add]
    map_mul' := by
      intro x y
      rw [← trunc_trunc_mul_trunc, ← Polynomial.coe_mul, ht, map_mul]
    commutes' := by
      intro q
      change Polynomial.aeval a (trunc _ (C q)) = _
      rw [trunc_C, Polynomial.aeval_C]
  }
  refine ⟨f, ?_⟩
  change Polynomial.aeval a (trunc _ X) = _
  rw [trunc_X, Polynomial.aeval_X]

private theorem hom_eq_sum (f : ℚ⟦X⟧ →ₐ[ℚ] A) {n : ℕ} (hn : f X ^ n = 0) (s : ℚ⟦X⟧) :
    f s = ∑ i ∈ Finset.range n, coeff i s • f X ^ i := by
  let t := ∑ i ∈ Finset.range n, coeff i s • (X : ℚ⟦X⟧) ^ i
  have hd : X ^ n ∣ s - t := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    simp [t, coeff_X_pow, hi]
  have h : f s = f t := by
    obtain ⟨q, hq⟩ := hd
    rw [← sub_eq_zero, ← map_sub, hq, map_mul, map_pow, hn, zero_mul]
  rw [h]
  simp [t]

private theorem hom_exp (f : ℚ⟦X⟧ →ₐ[ℚ] A) (h : IsNilpotent (f X)) :
    f (exp ℚ) = IsNilpotent.exp (f X) := by
  obtain ⟨n, hn⟩ := h
  rw [hom_eq_sum f hn, IsNilpotent.exp_eq_sum hn]
  simp [coeff_exp]

/-- The finite log(1+x) series (for nilpotent x). -/
def logOnePlus (a : A) : A :=
  ∑ i ∈ Finset.range (nilpotencyClass a), ((-1 : ℚ) ^ (i+1) / i) • a ^ i

private theorem hom_log_aux (f : ℚ⟦X⟧ →ₐ[ℚ] A) {n : ℕ} (hn : f X ^ n = 0) :
    f (log ℚ) = ∑ i ∈ Finset.range n, ((-1 : ℚ) ^ (i+1) / i) • f X ^ i := by
  rw [hom_eq_sum f hn]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i = 0 <;> simp [h]

private theorem hom_log (f : ℚ⟦X⟧ →ₐ[ℚ] A) (h : IsNilpotent (f X)) :
    f (log ℚ) = logOnePlus (f X) :=
  hom_log_aux f (pow_nilpotencyClass h)

theorem logOnePlus_eq_sum {n : ℕ} (hn : a ^ n = 0) :
    logOnePlus a = ∑ i ∈ Finset.range n, ((-1 : ℚ) ^ (i+1) / i) • a ^ i := by
  have h : IsNilpotent a := ⟨n, hn⟩
  obtain ⟨f, rfl⟩ := exists_hom h
  rw [← hom_log f h, hom_log_aux f hn]

theorem isNilpotent_log (h : IsNilpotent a) : IsNilpotent (logOnePlus a) := by
  obtain ⟨f, rfl⟩ := exists_hom h
  obtain ⟨s, hs⟩ := X_dvd_iff.mpr (constantCoeff_log (A := ℚ))
  rw [← hom_log f h, hs, map_mul]
  exact ((Commute.all X s).map f).isNilpotent_mul_right h

theorem logOnePlus_exp_sub_one (h : IsNilpotent a) :
    logOnePlus (IsNilpotent.exp a - 1) = a := by
  obtain ⟨f, rfl⟩ := exists_hom h
  let g := f.comp (substAlgHom HasSubst.exp_sub_one)
  have hg : g X = IsNilpotent.exp (f X) - 1 := by
    dsimp only [g]
    rw [AlgHom.comp_apply, substAlgHom_X, map_sub, map_one, hom_exp f h]
  rw [← hg, ← hom_log g (hg.symm ▸ h.isNilpotent_exp_sub_one)]
  dsimp only [g]
  rw [AlgHom.comp_apply, coe_substAlgHom, log_exp]

theorem exp_logOnePlus (h : IsNilpotent a) :
    IsNilpotent.exp (logOnePlus a) = a + 1 := by
  obtain ⟨f, rfl⟩ := exists_hom h
  let g := f.comp (substAlgHom HasSubst.log)
  have hg : g X = logOnePlus (f X) := by
    dsimp only [g]
    rw [AlgHom.comp_apply, substAlgHom_X, hom_log f h]
  rw [← hg, ← hom_exp g (hg.symm ▸ isNilpotent_log h), ← sub_eq_iff_eq_add, ← map_one g,
    ← map_sub]
  dsimp only [g]
  rw [AlgHom.comp_apply, coe_substAlgHom, exp_log]

end NilSeries

/-! ## Matrices -/

open Matrix

variable {K L n : Type*} [Field K] [Field L] [Fintype n] [DecidableEq n]
variable {X Y : Matrix n n K} {g h : GL n K}

theorem isNilpotent_iff_pow_card : IsNilpotent X ↔ X ^ Fintype.card n = 0 := by
  refine ⟨fun h => ?_, fun h => ⟨_, h⟩⟩
  have he := X.aeval_self_charpoly
  rw [sub_eq_zero.mp (isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero,
    map_pow, Polynomial.aeval_X] at he
  exact he

variable [CharZero K] [CharZero L]

open Classical in
/-- Exponential on nilpotent matrices, extended by the identity element. -/
def nilExp (X : Matrix n n K) : GL n K :=
  if h : IsNilpotent X then h.isUnit_exp.unit else 1

/-- Logarithm on unipotent matrices, globally defined via a truncated series. -/
def nilLog (g : GL n K) : Matrix n n K :=
  ∑ i ∈ Finset.range (Fintype.card n),
    ((-1 : ℚ) ^ (i+1) / i) • (g.val - 1) ^ i

theorem nilExp_val (hX : IsNilpotent X) : (nilExp X).val = IsNilpotent.exp X := by
  rw [nilExp, dite_eq_left hX, IsUnit.unit_spec]

theorem nilExp_val_sum (hX : IsNilpotent X) :
    (nilExp X).val =
      ∑ i ∈ Finset.range (Fintype.card n), (i.factorial : ℚ)⁻¹ • X ^ i :=
  (nilExp_val hX).trans (IsNilpotent.exp_eq_sum (isNilpotent_iff_pow_card.mp hX))

theorem isUnip_nilExp (X : Matrix n n K) : IsUnip (nilExp X) := by
  by_cases h : IsNilpotent X
  · rw [IsUnip, nilExp_val h]
    exact h.isNilpotent_exp_sub_one
  · rw [nilExp, dite_eq_right h]
    exact isUnip_one

theorem nilLog_eq (hg : IsUnip g) :
    nilLog g = NilSeries.logOnePlus (g.val - 1) :=
  (NilSeries.logOnePlus_eq_sum (isNilpotent_iff_pow_card.mp hg)).symm

theorem isNilpotent_nilLog (hg : IsUnip g) : IsNilpotent (nilLog g) := by
  rw [nilLog_eq hg]
  exact NilSeries.isNilpotent_log hg

theorem nilLog_nilExp (hX : IsNilpotent X) : nilLog (nilExp X) = X := by
  rw [nilLog_eq (isUnip_nilExp X), nilExp_val hX]
  exact NilSeries.logOnePlus_exp_sub_one hX

theorem nilExp_nilLog (hg : IsUnip g) : nilExp (nilLog g) = g := by
  apply Units.ext
  rw [nilExp_val (isNilpotent_nilLog hg), nilLog_eq hg,
    NilSeries.exp_logOnePlus hg, sub_add_cancel]

@[simp]
theorem nilExp_zero : nilExp (0 : Matrix n n K) = 1 := by
  apply Units.ext
  rw [nilExp_val IsNilpotent.zero, IsNilpotent.exp_zero]
  rfl

@[simp]
theorem nilLog_one : nilLog (1 : GL n K) = 0 := by
  rw [← nilExp_zero, nilLog_nilExp IsNilpotent.zero]

theorem nilExp_add (hX : IsNilpotent X) (hY : IsNilpotent Y) (h : Commute X Y) :
    nilExp (X + Y) = nilExp X * nilExp Y := by
  apply Units.ext
  rw [nilExp_val (h.isNilpotent_add hX hY), Units.val_mul, nilExp_val hX, nilExp_val hY]
  exact IsNilpotent.exp_add_of_commute h hX hY

theorem nilExp_neg (X : Matrix n n K) :
    nilExp (-X) = (nilExp X)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one]
  by_cases h : IsNilpotent X
  · rw [← nilExp_add h.neg h (.neg_left (.refl _)), neg_add_cancel, nilExp_zero]
  · simp [nilExp, h]

theorem nilExp_add_smul (hX : IsNilpotent X) (s t : K) :
    nilExp ((s+t) • X) = nilExp (s • X) * nilExp (t • X) := by
  rw [add_smul]
  exact nilExp_add (hX.smul _) (hX.smul _) (((Commute.refl _).smul_left _).smul_right _)

theorem nilExp_natCast_smul (hX : IsNilpotent X) (m : ℕ) :
    nilExp ((m : K) • X) = nilExp X ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ, nilExp_add_smul hX, ih, one_smul, pow_succ]

theorem commute_nilLog (h : Commute X g.val) : Commute X (nilLog g) :=
  Commute.sum_right _ _ _ fun _ _ =>
    ((h.sub_right (.one_right _)).pow_right _).smul_right _

theorem commute_nilExp (h : Commute X Y) : Commute X (nilExp Y).val := by
  by_cases hY : IsNilpotent Y
  · rw [nilExp_val_sum hY]
    exact Commute.sum_right _ _ _ fun _ _ => (h.pow_right _).smul_right _
  · rw [nilExp, dite_eq_right hY]
    exact Commute.one_right _

theorem nilLog_mul (hg : IsUnip g) (hh : IsUnip h) (hc : Commute g h) :
    nilLog (g * h) = nilLog g + nilLog h := by
  have he := commute_nilLog (commute_nilLog hc.symm.units_val).symm
  have h₁ := isNilpotent_nilLog hg
  have h₂ := isNilpotent_nilLog hh
  have heq := nilExp_add h₁ h₂ he
  rw [nilExp_nilLog hg, nilExp_nilLog hh] at heq
  rw [← heq]
  exact nilLog_nilExp (he.isNilpotent_add h₁ h₂)

theorem nilLog_inv (hg : IsUnip g) : nilLog g⁻¹ = -nilLog g := by
  have he := nilExp_neg (nilLog g)
  rw [nilExp_nilLog hg] at he
  rw [← he, nilLog_nilExp (isNilpotent_nilLog hg).neg]

section Map

variable (f : Matrix n n K →+* Matrix n n L)

theorem map_nilLog (g : GL n K) :
    f (nilLog g) = nilLog (Units.map f.toMonoidHom g) := by
  simp [nilLog, map_rat_smul]

theorem map_nilExp (hf : Function.Injective f) (X : Matrix n n K) :
    Units.map f.toMonoidHom (nilExp X) = nilExp (f X) := by
  by_cases h : IsNilpotent X
  · apply Units.ext
    change f (nilExp X).val = _
    rw [nilExp_val h, nilExp_val (h.map f)]
    exact h.map_exp f
  · have h' : ¬ IsNilpotent (f X) := by
      rintro ⟨k, hk⟩
      exact h ⟨k, hf (by rw [map_pow, hk, map_zero])⟩
    simp [nilExp, h, h']

end Map

theorem nilLog_map (σ : K →+* L) (g : GL n K) :
    nilLog (GeneralLinearGroup.map σ g) = (nilLog g).map σ :=
  (map_nilLog σ.mapMatrix g).symm

theorem nilExp_map (σ : K →+* L) (X : Matrix n n K) :
    nilExp (X.map σ) = GeneralLinearGroup.map σ (nilExp X) :=
  (map_nilExp σ.mapMatrix (Matrix.map_injective σ.injective) X).symm

end OAI.NumberTheory.Transcendence.Groups
