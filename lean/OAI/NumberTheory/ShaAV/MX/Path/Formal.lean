module

public import Mathlib.RingTheory.MvPowerSeries.Substitution

/-!
# Formal reversion

We need the formal inverse function theorem for right-sized substitutions.
The proof records the Picard iterates, so analytic or integral estimates on
the inverse can transfer by coefficient stability.
-/

public section

noncomputable section

namespace MvPowerSeries

open Finsupp

variable {σ τ R : Type*} [CommRing R]

private lemma cc_monomial_subst
    {a : σ → MvPowerSeries τ R} (ha : ∀ i, constantCoeff (a i) = 0)
    {e : σ →₀ ℕ} (he : e ≠ 0) :
    constantCoeff (e.prod (fun i n => (a i) ^ n)) = 0 := by
  obtain ⟨i, hi⟩ := e.support_nonempty_iff.mpr he
  rw [Finsupp.prod, map_prod]
  exact Finset.prod_eq_zero hi (by rw [map_pow, ha, zero_pow (mem_support_iff.mp hi)])

private lemma coeff_monomial_subst_congr
    {a b : σ → MvPowerSeries τ R} (ha : ∀ i, constantCoeff (a i) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0) {n : ℕ}
    (hab : ∀ i d, degree d < n → coeff d (a i) = coeff d (b i))
    (e : σ →₀ ℕ) (d : τ →₀ ℕ) (hd : degree d ≤ n)
    (hs : ∀ i, e = single i 1 → degree d < n) :
    coeff d (e.prod (fun i k => (a i) ^ k)) =
      coeff d (e.prod (fun i k => (b i) ^ k)) := by
  classical
  induction d using (measure degree).wf.induction generalizing e with
  | h d ih =>
    by_cases he : e = 0
    · simp [he]
    obtain ⟨i, hi⟩ := e.support_nonempty_iff.mpr he
    obtain ⟨f, rfl⟩ := exists_add_of_le
      (single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (mem_support_iff.mp hi)))
    simp only [prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add ..),
      prod_single_index, pow_zero, pow_one]
    by_cases hf : f = 0
    · subst f
      simpa using hab i d (hs i (add_zero _))
    rw [coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    rintro ⟨d₁, d₂⟩ h
    have hadd : degree d₁ + degree d₂ = degree d := by
      rw [← map_add, show d₁ + d₂ = d from Finset.mem_antidiagonal.mp h]
    dsimp
    by_cases h₁ : degree d₁ = 0
    · simp [(degree_eq_zero_iff d₁).mp h₁, ha, hb]
    by_cases h₂ : degree d₂ = 0
    · simp [(degree_eq_zero_iff d₂).mp h₂,
        cc_monomial_subst ha hf, cc_monomial_subst hb hf]
    have hlt : degree d₂ < degree d := by omega
    rw [hab i d₁ (by omega), ih d₂ hlt f (by omega) (by intros; omega)]

/-- Stability under Picard iteration gains one order in the absence
of a linear part in the outer function. -/
lemma coeff_subst_congr_gain [Finite σ]
    {a b : σ → MvPowerSeries τ R} (ha : ∀ i, constantCoeff (a i) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0) (d : τ →₀ ℕ)
    (hab : ∀ i e, degree e < degree d → coeff e (a i) = coeff e (b i))
    {f : MvPowerSeries σ R} (hf : ∀ i, coeff (single i 1) f = 0) :
    coeff d (subst a f) = coeff d (subst b f) := by
  rw [coeff_subst (hasSubst_of_constantCoeff_zero ha),
    coeff_subst (hasSubst_of_constantCoeff_zero hb)]
  apply finsum_congr
  intro e
  by_cases he : coeff e f = 0
  · simp [he]
  rw [coeff_monomial_subst_congr ha hb hab e d le_rfl]
  rintro i rfl
  exact (he (hf i)).elim

lemma coeff_single_subst [Fintype σ] {a : σ → MvPowerSeries τ R}
    (ha : ∀ i, constantCoeff (a i) = 0) (f : MvPowerSeries σ R) (j : τ) :
    coeff (single j 1) (subst a f) =
      ∑ i, coeff (single i 1) f * coeff (single j 1) (a i) := by
  classical
  let lin : MvPowerSeries σ R := ∑ i, coeff (single i 1) f • X i
  have sl : ∀ i, coeff (single i 1) (f - lin) = 0 := by
    intro i
    simp [lin, coeff_X, single_left_inj]
  have t : coeff (single j 1) (subst a (f - lin)) = 0 := by
    rw [coeff_subst_congr_gain (b := 0) ha (by simp) _ _ sl,
      subst_zero_eq_C_constantCoeff]
    · simp [coeff_C]
    intro i d h
    rw [degree_single] at h
    simp [(degree_eq_zero_iff d).mp (by omega), ha, coeff_zero]
  have h := hasSubst_of_constantCoeff_zero ha
  rw [subst_sub h, map_sub, sub_eq_zero] at t
  rw [t, ← substAlgHom_apply h]
  simp only [lin, map_sum, map_smul, substAlgHom_X, smul_eq_mul]

/-- A pointed endomorphism of the formal disk tangent to the identity. -/
structure Unipotent (f : σ → MvPowerSeries σ R) : Prop where
  cc : ∀ i, constantCoeff (f i) = 0
  lin : ∀ i j, coeff (single j 1) (f i) = coeff (single j 1) (X i)

@[expose]
def revertIter (f : σ → MvPowerSeries σ R) : ℕ → σ → MvPowerSeries σ R
  | 0 => 0
  | n + 1 => fun i => X i - subst (revertIter f n) (f i - X i)

/-- The formal inverse, given by stabilized Picard iteration. -/
def revert (f : σ → MvPowerSeries σ R) (i : σ) : MvPowerSeries σ R :=
  fun d => coeff d (revertIter f (degree d) i)

namespace Unipotent

variable [Finite σ] {f : σ → MvPowerSeries σ R} (hf : Unipotent f)

lemma hasSubst (hf : Unipotent f) : HasSubst f :=
  hasSubst_of_constantCoeff_zero hf.cc

include hf

lemma cc_revertIter (n : ℕ) (i : σ) :
    constantCoeff (revertIter f n i) = 0 := by
  induction n generalizing i with
  | zero => simp [revertIter]
  | succ n ih =>
    rw [revertIter, map_sub, constantCoeff_X,
      constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero ih) ih]
    · simp
    simp [hf.cc]

lemma cc_revert (i : σ) : constantCoeff (revert f i) = 0 := by
  change coeff 0 (revertIter f _ i) = 0
  rw [coeff_zero_eq_constantCoeff_apply, hf.cc_revertIter]

lemma coeff_revertIter {d : σ →₀ ℕ} {n : ℕ} (hd : degree d ≤ n) (i : σ) :
    coeff d (revertIter f n i) = coeff d (revert f i) := by
  suffices ∀ m ≤ n, degree d ≤ m →
      coeff d (revertIter f n i) = coeff d (revertIter f m i) from
    this _ hd le_rfl
  clear hd
  intro m hmn hdm
  induction m generalizing n d i with
  | zero => simp [(degree_eq_zero_iff d).mp (by omega), hf.cc_revertIter]
  | succ m ih =>
    obtain _ | n := n
    · omega
    simp only [revertIter, map_sub]
    congr 1
    exact coeff_subst_congr_gain (hf.cc_revertIter n) (hf.cc_revertIter m)
      d (fun _ _ h => ih _ (by omega) (by omega))
      (by simp [hf.lin])

lemma revert_eq (i : σ) :
    revert f i = X i - subst (revert f) (f i - X i) := by
  ext d
  rw [← hf.coeff_revertIter (Nat.le_succ (degree d)), revertIter,
    map_sub, map_sub]
  congr 1
  exact coeff_subst_congr_gain (hf.cc_revertIter _) hf.cc_revert d
    (fun _ _ h => hf.coeff_revertIter h.le _) (by simp [hf.lin])

lemma subst_revert_left (i : σ) : subst (revert f) (f i) = X i := by
  have h := hf.revert_eq i
  have hs := hasSubst_of_constantCoeff_zero hf.cc_revert
  rw [subst_sub hs, subst_X hs, sub_sub_eq_add_sub] at h
  exact (add_left_cancel (a := revert f i)) ((sub_eq_iff_eq_add.mp h.symm).symm.trans
    (add_comm _ _))

protected lemma revert : Unipotent (revert f) where
  cc := hf.cc_revert
  lin i j := by
    classical
    letI := Fintype.ofFinite σ
    rw [hf.revert_eq, map_sub, coeff_single_subst hf.cc_revert]
    simp [hf.lin]

lemma revert_revert (i : σ) : revert (revert f) i = f i := by
  have h := subst_comp_subst_apply hf.revert.hasSubst hf.revert.revert.hasSubst (f i)
  rw [hf.subst_revert_left, subst_X hf.revert.revert.hasSubst,
    funext hf.revert.subst_revert_left, subst_self] at h
  exact h

lemma subst_revert_right (i : σ) : subst f (revert f i) = X i := by
  simpa only [funext hf.revert_revert] using hf.revert.subst_revert_left i

lemma revert_unique {g : σ → MvPowerSeries σ R} (hg : HasSubst g)
    (h : ∀ i, subst g (f i) = X i) (i : σ) : g i = revert f i := by
  simpa only [hf.subst_revert_right, subst_X hg, h, subst_self, id_eq] using
    subst_comp_subst_apply hf.hasSubst hg (revert f i)

variable {S : Type*} [CommRing S]

omit [Finite σ] in
protected lemma map (φ : R →+* S) : Unipotent (fun i => map φ (f i)) where
  cc i := by simp [hf.cc]
  lin i j := by rw [coeff_map, hf.lin, ← coeff_map, map_X]

lemma map_revert (φ : R →+* S) (i : σ) :
    map φ (revert f i) = revert (fun j => map φ (f j)) i := by
  refine (hf.map φ).revert_unique (hf.revert.hasSubst.map φ) ?_ i
  intro j
  rw [← map_subst hf.revert.hasSubst, hf.subst_revert_left, map_X]

end Unipotent

end MvPowerSeries
