module

public import OAI.NumberTheory.Transcendence.Schanuel.Orbit.LogPlane
import OAI.NumberTheory.Transcendence.Schanuel.Orbit.Specialization
import OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Gap
import OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Root
import all OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Index
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Installing the affine plane on a sheet

* Across the sheet we have analytic logarithms. Their rational
  relations propagate from the center by analytic branch transport.
* The plane has low complexity. By the favorable-scale gap it
  contains not just the logarithm vector but also the corresponding
  vector of substitute values.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Orbit

open PolynomialGap Filter Metric Complex MvPolynomial

variable {t : Type} [Fintype t] {m : ℕ} {x : t → ℂ} {idx : Fin m → t}
  (S : Family x idx)

local notation "a" => x ∘ idx

private abbrev cost (n : ℕ) := amp (S.k n) S.ξ

private abbrev err (n : ℕ) := Real.exp (-amp (S.k n) (1 + S.ξ / 2))

private lemma one_cost (n : ℕ) : 1 ≤ cost S n :=
  Real.one_le_rpow (Nat.one_le_cast.mpr ((by decide : 1 ≤ 2).trans (S.k_large n))) S.hξ.1.le

private lemma fine (n : ℕ) {A} (hA : A ∈ ball a (S.r n)) (i) :
    dist (S.w n A i) (x i) ≤ Real.exp (-amp (S.k n) (1 + S.ξ)) :=
  (dist_le_pi_dist _ _ i).trans ((S.sheet n).close _ hA)

private lemma weak (n : ℕ) :
    Real.exp (-amp (S.k n) (1 + S.ξ)) ≤ err S n :=
  Real.exp_le_exp.mpr (neg_le_neg (amp_mono
    ((by decide : 1 ≤ 2).trans (S.k_large n)) (by linarith [S.hξ.1])))

/-- Any small integral relation on a close-by tuple also holds on the sheet. -/
private def Grips (n : ℕ) : Prop :=
  ∀ (A) (_ : A ∈ ball a (S.r n)) (J : Type) [Fintype J]
    (slot : J → t) (b : J → ℂ)
    (_ : ∀ i, dist (b i) (x (slot i)) ≤ err S n)
    (v : J → ℤ) (_ : ∑ i, ‖v i‖ ≤ cost S n)
    (c : ℤ) (_ : ‖c‖ ≤ 1),
    ∑ i, (v i : ℂ) * b i = c →
    ∑ i, (v i : ℂ) * S.w n A (slot i) = c

private lemma leap (c r s u : ℝ) (hu : u < s) (hr : r < s) :
    ∀ᶠ k in atTop,
      c * amp k u * Real.exp (-amp k s) < Real.exp (-amp k r) := by
  filter_upwards [amp_lt (2*c) _ _ hu, amp_lt 2 _ _ hr] with k h₁ h₂
  rw [← lt_div_iff₀ (Real.exp_pos _), ← Real.exp_sub]
  exact lt_of_lt_of_le (by linarith) (Real.add_one_le_exp _)

private lemma eventually_grips : ∀ᶠ n in atTop, Grips S n := by
  classical
  have lo := S.hξ.1
  have hi := S.hξ.2
  filter_upwards [S.scales.eventually
    (leap 2 (1-S.ξ) (1+S.ξ/2) S.ξ (by linarith) (by linarith))] with n hn
  intro A hA J _ slot b hb v hv c hc eq
  let P := ∑ i, C (v i) * X (slot i) - C c
  have deg : P.totalDegree ≤ 1 := (totalDegree_sub ..).trans <| max_le
    (totalDegree_finsetSum_le fun i _ => (totalDegree_mul ..).trans (by rw [totalDegree_C]; simp))
    (by rw [totalDegree_C]; norm_num)
  have coeff (j) : ‖P.coeff j‖ ≤ Real.exp (cost S n) := by
    change ‖(AddMonoidAlgebra.coeff P) j‖ ≤ _
    unfold P
    erw [MvPolynomial.coeff_sub, coeff_sum, coeff_C]
    refine (norm_sub_le ..).trans (le_trans (add_le_add
      ((norm_sum_le_of_le _ fun i _ => ?_).trans hv) ?_) (Real.add_one_le_exp _))
    · erw [coeff_C_mul, coeff_X]
      split <;> simp
    · split
      · exact hc
      · simp
  have gap := (S.sheet n).gap P
    (le_trans (by exact_mod_cast deg) (one_cost S n)) coeff A hA
  simp only [P, map_sub, map_sum, map_mul, aeval_X, map_intCast, eq_intCast] at gap
  by_contra ne
  apply (gap (sub_ne_zero.mpr ne)).not_gt
  apply lt_of_le_of_lt _ hn
  rw [← eq, ← Finset.sum_sub_distrib, mul_comm 2, mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right hv (by positivity))
  rw [Finset.sum_mul]
  refine norm_sum_le_of_le _ (fun i _ => ?_)
  rw [← mul_sub, norm_mul, ← dist_eq_norm_sub, two_mul]
  rw [show ‖(v i : ℂ)‖ = ‖v i‖ by simp [Int.norm_eq_abs]]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (dist_triangle_right ..).trans (add_le_add ((fine S _ hA _).trans (weak S _)) (hb i))

private lemma err_one (n : ℕ) : err S n ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr amp_nonneg)

variable {ι : Type}

local notation "τ" => tatePeriod

private structure Logs (z y : Option ι → t) (n : ℕ) where
  L : (Fin m → ℂ) → Option ι → ℂ
  analytic (i) : AnalyticOnNhd ℂ (fun A => L A i) (ball a (S.r n))
  ex {A} : A ∈ ball a (S.r n) → ∀ i, exp (L A i) = S.w n A (y i)
  close {A} : A ∈ ball a (S.r n) → ∀ i, dist (L A i) (x (z i)) ≤ err S n
  period {A} : A ∈ ball a (S.r n) → L A none = τ

private lemma logarithms [Fintype ι] (z y : Option ι → t)
    (period : x (z none) = τ) (ex : ∀ i, exp (x (z i)) = x (y i)) :
    ∀ᶠ n in atTop, Nonempty (Logs S z y n) := by
  have hbd (i) : ∀ᶠ n in atTop,
      2 * ‖(x (y i))⁻¹‖ * Real.exp (-amp (S.k n) (1 + S.ξ)) ≤ err S n := by
    have lo := S.hξ.1
    filter_upwards [S.scales.eventually (leap (2 * ‖(x (y i))⁻¹‖)
      (1 + S.ξ/2) (1 + S.ξ) 0 (by linarith) (by linarith))] with n h
    simpa only [err, amp, Real.rpow_zero, mul_one] using h.le
  filter_upwards [eventually_all.mpr hbd, eventually_grips S] with n bd grip
  let q A i := (x (y i))⁻¹ * (S.w n A (y i) - x (y i))
  have small {A} (hA : A ∈ ball a (S.r n)) (i) : 2 * ‖q A i‖ ≤ err S n := by
    unfold q
    rw [norm_mul, ← mul_assoc, ← dist_eq_norm_sub]
    exact le_trans (mul_le_mul_of_nonneg_left (fine S _ hA _) (by positivity)) (bd i)
  have half {A} (hA : A ∈ ball a (S.r n)) (i) : ‖q A i‖ ≤ 1 / 2 := by
    linarith [(small hA i).trans (err_one S n)]
  have slit {A} (hA : A ∈ ball a (S.r n)) (i) :=
    mem_slitPlane_of_norm_lt_one ((half hA i).trans_lt (by norm_num))
  refine ⟨fun A i => x (z i) + log (1 + q A i), ?_, ?_, ?_, ?_⟩
  · intro i A hA
    exact analyticAt_const.add ((analyticAt_const.add (analyticAt_const.mul
      ((analytic_slot _ _ hA).sub analyticAt_const))).clog (slit hA i))
  · intro A hA i
    have hy : x (y i) ≠ 0 := ex i ▸ exp_ne_zero _
    rw [exp_add, ex, exp_log (slitPlane_ne_zero (slit hA i)), mul_add]
    unfold q
    rw [mul_inv_cancel_left₀ hy]
    simp
  · intro A hA i
    rw [dist_eq_norm_sub, add_sub_cancel_left]
    exact (norm_log_one_add_half_le_self (half hA i)).trans
      ((mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)).trans (small hA i))
  · intro A hA
    have h₁ : x (y none) = 1 := by rw [← ex, period, exp_tatePeriod]
    have h₂ : S.w n A (y none) = 1 := by
      simpa using grip A hA Unit (fun _ => y none) (fun _ => 1)
        (fun _ => by rw [h₁, dist_self]; exact (Real.exp_pos _).le) (fun _ => 1)
        (by simpa using one_cost S n) 1 (by simp) (by simp)
    simp [q, h₁, h₂, period]

private lemma vanishes (v : ℂ) (h : ∀ d : ℕ, exp (v / 2 ^ d) = 1) : v = 0 := by
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt ‖v‖ (by norm_num : (1:ℝ) < 2)
  have small : ‖v / 2 ^ d‖ < 1 := by simpa [div_lt_one (by positivity : (0:ℝ) < 2 ^ d)]
  have hi := abs_lt.mp ((abs_im_le_norm _).trans_lt
    (small.trans (by linarith [Real.two_le_pi] : 1 < Real.pi)))
  have e := log_exp hi.1 hi.2.le
  rw [h, log_one] at e
  exact (div_eq_zero_iff.mp e.symm).resolve_right (pow_ne_zero _ (by norm_num))

variable [Fintype ι] {S} {z y : Option ι → t} {n : ℕ}

/-- Propagate a relation by transport of the finite-level lifts in a
putative counterexample with independent base coordinates. -/
private lemma propagate (L : Logs S z y n) {J : Type} [Fintype J]
    (i : J → Option ι) (v : J → ℤ)
    (h : ∑ j, (v j : ℂ) * L.L a (i j) = 0) {A} (hA : A ∈ ball a (S.r n)) :
    ∑ j, (v j : ℂ) * L.L A (i j) = 0 := by
  have han : ContinuousAt (fun B => ∑ j, (v j : ℂ) * L.L B (i j)) A :=
    tendsto_finsetSum _ (fun _ _ => continuousAt_const.mul
      (L.analytic _ _ hA).continuousAt)
  by_contra hn
  obtain ⟨B, ⟨hB, ne⟩, ai⟩ := (mem_closure_iff_nhds.mp (dense A))
    _ (inter_mem (isOpen_ball.mem_nhds hA) (han.eventually_ne hn))
  refine ne (vanishes _ (fun d => ?_))
  obtain ⟨σ, _, eq⟩ := transport L.L y L.analytic (fun _ => L.ex) d hB ai
  have prod (D) :
      exp ((∑ j, (v j : ℂ) * L.L D (i j)) / 2 ^ d) =
        ∏ j, exp (L.L D (i j) / 2 ^ d) ^ v j := by
    simp only [Finset.sum_div, mul_div_assoc, exp_sum, exp_int_mul]
  rw [prod]
  simp_rw [← eq, ← map_zpow₀, ← map_prod, ← prod, h]
  simp

open IntermediateField

private theorem install (grip : Grips S n) (L : Logs S z y n)
    {F : IntermediateField ℚ ℂ} (mem : ∀ i, S.w n a i ∈ F)
    {J : Finset ι} {R : ℕ} (p : Plan F (L.L a) J R)
    (size : ((Fintype.card ι : ℝ) + 2) * R ≤ cost S n) :
    Nonempty (SheetOrbit S z y n R) := by
  let rel i (f : Option ι → ℂ) :=
    (p.p : ℂ) * f i = ∑ j, (p.W i j : ℂ) * f (col J j)
  have both {A} (hA : A ∈ ball a (S.r n)) (i) :
      rel i (L.L A) ∧ rel i (S.w n A ∘ z) := by
    let slot (j : Option (Option J)) := j.elim i (col J)
    let v (j : Option (Option J)) := j.elim (p.p : ℤ) (fun k => -p.W i k)
    have iff (f) : rel i f ↔ ∑ j, (v j : ℂ) * f (slot j) = 0 := by
      rw [Fintype.sum_option]
      simp only [slot, v, Option.elim_none, Option.elim_some, Int.cast_natCast, Int.cast_neg,
        neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero]
      rfl
    have h := propagate L slot v ((iff _).mp (p.logs i)) hA
    refine ⟨(iff _).mpr h, (iff _).mpr ?_⟩
    rw [← Int.cast_zero]
    apply grip A hA _ (z ∘ slot) (L.L A ∘ slot) (fun _ => L.close hA _) v _ 0
      (by simp) (h.trans (Int.cast_zero).symm)
    have bound (j) : ‖v j‖ ≤ (R : ℝ) := by
      rcases j with _ | j
      · simpa [v] using p.bound
      · simpa [v, Int.norm_eq_abs] using (Nat.cast_le (α := ℝ)).mpr (p.height i j)
    refine le_trans ((Finset.sum_le_card_nsmul _ _ _ fun j _ => bound j).trans ?_) size
    simp only [Finset.card_univ, Fintype.card_option, Fintype.card_coe, nsmul_eq_mul]
    gcongr
    exact_mod_cast Nat.add_le_add_right J.card_le_univ 2
  refine ⟨J, p.p, p.pos, p.even, p.bound, p.W, p.height, p.pivot, p.offdiag, L.L,
    L.analytic, L.ex, L.period, L.close, fun h i => (both h i).1, fun h i => (both h i).2, ?_⟩
  intro u d
  obtain ⟨σ, hσ⟩ := p.shift u d
  exact ⟨σ.symm.restrictScalars ℚ, fun i => σ.symm.commutes ⟨_, mem i⟩,
    fun i => σ.symm_apply_eq.mpr (hσ i).symm⟩

/-- Every fixed polynomial cost fits within the favorable-scale gap. -/
private theorem subpower_cost (S : Family x idx) (d : ℕ) (u : ℝ) :
    ∀ᶠ n in atTop, u * (((2 * S.H n)^d : ℕ) : ℝ) ≤ cost S n := by
  -- As in Approximation.ScalePacket, here using amp arithmetic.
  let v := S.ξ / (1 + d)
  have hv : 0 < v := div_pos S.hξ.1 (by positivity)
  filter_upwards [S.subpower v hv, S.scales.eventually (amp_large (u * 2^d) v hv)] with n hn h
  rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, mul_pow, ← mul_assoc]
  apply (mul_le_mul h (pow_le_pow_left₀ (by positivity) hn d) (by positivity) amp_nonneg).trans
  change _ * amp _ v ^ d ≤ amp (S.k n) S.ξ
  rw [amp_pow, amp_mul ((by decide : 1 ≤ 2).trans (S.k_large n)),
    ← mul_one_add, div_mul_cancel₀ _ (by positivity)]

private theorem landing (est : Estimates) (S : Family x idx) (z y : Option ι → t)
    (period : x (z none) = τ) (he : ∀ i, exp (x (z i)) = x (y i)) :
    ∃ C : ℕ, ∀ᶠ n in atTop, Nonempty (SheetOrbit S z y n ((2 * S.H n) ^ C)) := by
  obtain ⟨d₀, hd₀⟩ := exists_nat_gt (1 + ‖x‖)
  let d := 1 + Fintype.card t + Fintype.card ι + d₀
  obtain ⟨c, hc⟩ := est.exists_chart m ι
  let D := d * (c + 1) * (2 + Fintype.card (Option ι) + 4)
  refine ⟨D, ?_⟩
  filter_upwards [logarithms S z y period he, eventually_grips S,
    subpower_cost S D (Fintype.card ι + 2)] with n h grip size
  obtain ⟨L⟩ := h
  let F := adjoin ℚ (Set.range (x ∘ idx) ∪ Set.range (S.w n a))
  have mem (i) : S.w n a i ∈ F := subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)
  have ha : a ∈ ball a (S.r n) := mem_ball_self (S.sheet n).radius
  have exmem (i) : exp (L.L a i) ∈ F := by rw [L.ex ha]; apply mem
  have root := (S.sheet n).sizedRoot ha
  let H := (2 * S.H n)^d
  have pos := S.hH n
  have dbl : 2 ≤ 2 * S.H n := by omega
  have self : 2 * S.H n ≤ H := Nat.le_self_pow (by omega) _
  have rank : (adjoin ℚ (Set.range (x ∘ idx))).relrank F ≤ H :=
    (root_relrank _ root S.indep).trans (by
      rw [← Nat.cast_pow, Nat.cast_le]
      unfold H
      gcongr <;> omega)
  have yroot (i) : SizedRoot a H (exp (L.L a i)) := by
    rw [L.ex ha]
    exact (root _).mono (by omega)
  obtain ⟨J, chart⟩ := hc H a F (fun i => exp (L.L a (some i))) (by omega)
    S.indep (adjoin.mono _ _ _ Set.subset_union_left) rank
    (fun _ => exmem _) (fun _ => exp_ne_zero _) (fun _ => yroot _)
  have sq : H ≤ H^(c+1) := Nat.le_self_pow (by omega) _
  have big : d ≤ H := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left dbl d)
  have bound (i) : ‖L.L a i‖ ≤ ((H^(c+1) : ℕ) : ℝ) := by
    apply le_trans (norm_le_norm_add_norm_sub' _ (x (z i)))
    refine le_trans ?_ (hd₀.le.trans (Nat.cast_le.mpr (by omega)))
    rw [← dist_eq_norm_sub, add_comm]
    exact add_le_add ((L.close ha i).trans (err_one S n)) (norm_le_pi_norm x _)
  obtain ⟨p⟩ := plan (chart.weaken (by exact pow_le_pow_right₀ (by omega) (Nat.le_succ c)))
    (L.period ha) exmem bound (J.card_le_univ.trans (by omega)) (by omega)
  unfold D at size ⊢
  rw [pow_mul, pow_mul] at size ⊢
  exact install grip L mem p size

public theorem SheetOrbits.of_estimates : Estimates → SheetOrbits :=
  fun he => ⟨fun S => landing he S⟩

end OAI.NumberTheory.Transcendence.Schanuel.Orbit
