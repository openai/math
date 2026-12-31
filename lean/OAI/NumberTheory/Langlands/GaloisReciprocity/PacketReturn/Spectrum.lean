module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.PacketReturn.Setup

/-!
# Solving the recurrence

No simplicity assumption: induct on the multiset, observing
that the resonant term vanishes by boundedness.
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped ComplexConjugate InnerProductSpace Real

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.PacketReturn


lemma poly_cons (u : Circle) (m : Multiset Circle) :
    poly (u ::ₘ m) = poly m * (X - C (u : ℂ)) := by
  simp [poly, mul_comm]

lemma poly_root (m : Multiset Circle) (w : Circle) (h : w ∈ m) :
    (poly m).eval (w : ℂ) = 0 := by
  obtain ⟨m', rfl⟩ := Multiset.exists_cons_of_mem h
  simp [poly_cons]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private def shift : Module.End ℂ (ℤ → V) where
  toFun Z j := Z (j + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma shift_pow (n : ℕ) (Z : ℤ → V) (j : ℤ) :
    (shift ^ n : Module.End ℂ (ℤ → V)) Z j = Z (j + n) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (shift ^ n : Module.End ℂ (ℤ → V)) Z (j + 1) = _
    rw [ih]
    congr 1
    omega

private lemma kills_iff (P : ℂ[X]) (Z : ℤ → V) :
    Kills P Z ↔ aeval shift P Z = 0 := by
  simp only [Kills, aeval_def, eval₂_eq_sum, sum, ← Algebra.smul_def,
    LinearMap.sum_apply, LinearMap.smul_apply, funext_iff, Finset.sum_apply,
    Pi.zero_apply, Pi.smul_apply, shift_pow]

lemma kills_cons (u : Circle) (m : Multiset Circle) (Z : ℤ → V) :
    Kills (poly (u ::ₘ m)) Z ↔ Kills (poly m) (fun j => Z (j + 1) - (u : ℂ) • Z j) := by
  rw [kills_iff, kills_iff, poly_cons, map_mul, Module.End.mul_apply, map_sub,
    aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
  rfl

lemma kills_nil (Z : ℤ → V) : Kills (poly 0) Z ↔ Z = 0 := by
  simp [kills_iff, poly]

/-- Converse direction used for sharp examples and squarefree reduction. -/
lemma kills_of_expansion {ι : Type*} (s : Finset ι) (w : ι → Circle)
    (A : ι → V) (Z : ℤ → V)
    (h : ∀ j : ℤ, Z j = ∑ i ∈ s, (w i : ℂ) ^ j • A i)
    (P : ℂ[X]) (hP : ∀ i ∈ s, P.eval (w i : ℂ) = 0) : Kills P Z := by
  intro j
  simp_rw [h, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i hi
  calc
    _ = P.eval (w i : ℂ) • ((w i : ℂ) ^ j • A i) := by
      rw [eval_eq_sum, sum, Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro n _
      rw [add_comm j, zpow_add₀ (Circle.coe_ne_zero _), zpow_natCast]
      simp only [mul_smul]
    _ = 0 := by rw [hP i hi, zero_smul]

private lemma bounded_line (Y : ℤ → V) (K : ℝ) (h : ∀ j, ‖Y j‖ ≤ K)
    (v : V) (hstep : ∀ j, Y (j + 1) = Y j + v) (j : ℤ) : Y j = Y 0 := by
  have hpos (n : ℕ) : Y n = Y 0 + (n : ℂ) • v := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, hstep, ih, Nat.cast_succ, add_smul, one_smul, add_assoc]
  have hv : v = 0 := by
    by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_gt ((K + K) / ‖v‖)
    have hlo := (div_lt_iff₀ (norm_pos_iff.mpr hne)).mp hn
    have hhi := (norm_sub_le (Y n) (Y 0)).trans (add_le_add (h _) (h _))
    rw [hpos, add_sub_cancel_left, norm_smul, Complex.norm_natCast] at hhi
    exact hlo.not_ge hhi
  simp only [hv, add_zero] at hstep
  induction j using Int.induction_on with
  | zero => rfl
  | succ n ih => rw [hstep, ih]
  | pred n ih => rw [← hstep, sub_add_cancel, ih]

private lemma resonant (u : Circle) (R : ℤ → V) (K : ℝ) (hb : ∀ j, ‖R j‖ ≤ K)
    (v : V) (hs : ∀ j, R (j + 1) - (u : ℂ) • R j = (u : ℂ) ^ j • v) (j : ℤ) :
    R j = (u : ℂ) ^ j • R 0 := by
  let Y (j : ℤ) := ((u : ℂ) ^ j)⁻¹ • R j
  have nz := Circle.coe_ne_zero u
  have h : Y j = Y 0 := by
    apply bounded_line Y K _ ((u : ℂ)⁻¹ • v)
    · intro k
      dsimp only [Y]
      rw [sub_eq_iff_eq_add.mp (hs k), zpow_add₀ nz, zpow_one, smul_add, add_comm]
      congr 1
      · rw [mul_inv, mul_smul, inv_smul_smul₀ nz]
      · rw [mul_inv_rev, mul_smul, inv_smul_smul₀ (zpow_ne_zero _ nz)]
    · simpa only [Y, norm_smul, norm_inv, norm_zpow, Circle.norm_coe, one_zpow, inv_one, one_mul]
  calc
    _ = (u : ℂ) ^ j • Y j := by simp only [Y, smul_inv_smul₀ (zpow_ne_zero _ nz)]
    _ = _ := by rw [h]; simp [Y]

private lemma lift_step (s : Finset Circle) (u : Circle) (hu : u ∈ s)
    (A : Circle → V) (Z : ℤ → V) (K : ℝ) (hb : ∀ j, ‖Z j‖ ≤ K)
    (h : ∀ j, Z (j + 1) - (u : ℂ) • Z j = ∑ w ∈ s, (w : ℂ) ^ j • A w) :
    ∃ A' : Circle → V, ∀ j, Z j = ∑ w ∈ s, (w : ℂ) ^ j • A' w := by
  classical
  -- Particular solution for the non-resonant terms.
  let B (w : Circle) := ((w : ℂ) - (u : ℂ))⁻¹ • A w
  let R (j : ℤ) := Z j - ∑ w ∈ s, (w : ℂ) ^ j • B w
  have hbR (j : ℤ) : ‖R j‖ ≤ K + ∑ w ∈ s, ‖B w‖ := by
    refine (norm_sub_le _ _).trans (add_le_add (hb j) ((norm_sum_le _ _).trans ?_))
    simp [norm_smul, norm_zpow]
  have hs (j : ℤ) : R (j + 1) - (u : ℂ) • R j = (u : ℂ) ^ j • A u := by
    dsimp only [R]
    rw [smul_sub, sub_sub_sub_comm, h, Finset.smul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single_of_mem u hu]
    · simp [B]
    · intro w _ hne
      have hn : (w : ℂ) - (u : ℂ) ≠ 0 := sub_ne_zero.mpr (Circle.coe_injective.ne hne)
      rw [zpow_add₀ (Circle.coe_ne_zero _), zpow_one, mul_smul, smul_comm (u : ℂ),
        ← smul_sub, ← sub_smul]
      simp only [B, smul_inv_smul₀ hn, sub_self]
  refine ⟨fun w => (if w = u then R 0 else 0) + B w, fun j => ?_⟩
  simp only [smul_add, smul_ite, smul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
    ite_eq_left hu]
  exact sub_eq_iff_eq_add.mp (resonant u R _ hbR _ hs j)

/-- Bounded recurrent sequences admit a spectral expansion on
the *distinct* frequencies. -/
theorem expansion (m : Multiset Circle) (Z : ℤ → V)
    (K : ℝ) (hb : ∀ j, ‖Z j‖ ≤ K) (hr : Kills (poly m) Z)
    (s : Finset Circle) (hs : ∀ w ∈ m, w ∈ s) :
    ∃ A : Circle → V, ∀ j, Z j = ∑ w ∈ s, (w : ℂ) ^ j • A w := by
  induction m using Multiset.induction_on generalizing Z K with
  | empty =>
    exact ⟨0, by simp [(kills_nil _).mp hr]⟩
  | cons u m ih =>
    have hb' (j) : ‖Z (j + 1) - (u : ℂ) • Z j‖ ≤ K + K := by
      refine (norm_sub_le _ _).trans (add_le_add (hb _) ?_)
      simpa [norm_smul] using hb j
    obtain ⟨A, h⟩ := ih _ _ hb' ((kills_cons _ _ _).mp hr)
      (fun w hw => hs w (Multiset.mem_cons_of_mem hw))
    exact lift_step s u (hs _ (Multiset.mem_cons_self _ _)) A Z K hb h

/-- In particular any annihilator of the spectrum (e.g. the
squarefree reduction) gives a recurrence as well. -/
theorem kills_of_vanish (m : Multiset Circle) (Z : ℤ → V)
    (K : ℝ) (hb : ∀ j, ‖Z j‖ ≤ K) (hr : Kills (poly m) Z)
    (P : ℂ[X]) (hP : ∀ w ∈ m, P.eval (w : ℂ) = 0) : Kills P Z := by
  classical
  obtain ⟨A, h⟩ := expansion m Z K hb hr m.toFinset
    (fun _ => Multiset.mem_toFinset.mpr)
  exact kills_of_expansion _ id A Z h P fun w hw => hP w (Multiset.mem_toFinset.mp hw)

theorem Score.expand [DecidableEq Circle] {m : Multiset Circle}
    {Z : ℤ → V} (H : Score m Z) (j : ℤ) :
    ∃ A : Circle → V, ∀ n, Z (j + n) = ∑ w ∈ m.toFinset, (w : ℂ) ^ n • A w := by
  have hb (k : ℤ) : ‖Z k‖ ≤ 2 := by nlinarith [H.norm_sq k]
  obtain ⟨A, h⟩ := expansion m Z 2 hb H.recurrence m.toFinset
    (fun _ => Multiset.mem_toFinset.mpr)
  refine ⟨fun w => (w : ℂ) ^ j • A w, fun n => ?_⟩
  rw [h, add_comm]
  simp_rw [zpow_add₀ (Circle.coe_ne_zero _), mul_smul]

end OAI.NumberTheory.Langlands.GaloisReciprocity.PacketReturn
