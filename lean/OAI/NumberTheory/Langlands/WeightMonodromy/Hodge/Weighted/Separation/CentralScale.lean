module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Central
import Mathlib.Tactic.Linarith

/-!
# Separation implies geometric scale version
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted


open _root_.Filter Real
variable {p : ℕ} [Fact p.Prime]

theorem Separation.onScales {x : FinPlace ℚ → QpBar p} {S : Set (FinPlace ℚ)}
    (h : Separation x S) : SeparationOnScales x S := by
  obtain ⟨C, hC, B, hB, δ, hd, sep⟩ := h
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have p0 := zero_lt_one.trans p1
  have hl := Real.log_pos p1
  have sp := tendsto_pow_atTop_atTop_of_one_lt p1
  obtain ⟨f, f1, hf⟩ := ((eventually_ge_atTop 1).and (sp.eventually (eventually_ge_atTop C))).exists
  obtain ⟨C', hC'⟩ := exists_nat_gt (max 10 (20 * B))
  obtain ⟨i, hi⟩ := exists_nat_gt (max 1 (max (1 / δ) (1 / Real.log p)))
  obtain ⟨hi1, hi⟩ := max_lt_iff.mp hi
  obtain ⟨hid, hil⟩ := max_lt_iff.mp hi
  have ip := zero_lt_one.trans hi1
  obtain ⟨h10,h20⟩ := max_lt_iff.mp hC'
  have ip' : 1 ≤ i := by exact_mod_cast hi1.le
  refine ⟨C', f, i, by exact_mod_cast h10, f1, ip', fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast ip'.trans hn
  have st : Tendsto (fun m : ℕ => (p : ℝ) ^ (20 * m)) atTop atTop :=
    sp.comp (tendsto_atTop_mono (fun m => show m ≤ 20 * m by omega) tendsto_id)
  filter_upwards [st.eventually (sep n hn1), st.eventually (eventually_gt_atTop 1)] with m hm hY Y E hE
  have Yp : 0 < Y := zero_lt_one.trans hY
  have Yl : 0 < Real.log Y := Real.log_pos hY
  have Yeq : Real.log Y = 20 * (m : ℝ) * Real.log p := by
    dsimp only [Y]
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  have di : Y / (i * Real.log Y) < δ * Y / Real.log Y := by
    rw [← div_div]
    apply (div_lt_div_iff_of_pos_right Yl).mpr
    rw [div_lt_iff₀ ip]
    simpa only [one_mul, mul_one,  mul_comm, mul_assoc, mul_left_comm] using
      mul_lt_mul_of_pos_right ((div_lt_iff₀ hd).mp hid) Yp
  apply (di.trans_le (hm E hE)).trans_le
  rw [farCount, Nat.cast_le]
  apply Set.ncard_le_ncard _ ((finite_primes_le _).subset fun _ h => h.1.2)
  rintro q ⟨⟨qlo,qhi⟩,v,hv,hq,h⟩
  have hu : C ≤ 2 * (p : ℝ) ^ f :=
    hf.trans (le_mul_of_one_le_left (pow_nonneg p0.le _) (by norm_num))
  refine ⟨⟨qlo,qhi.trans (mul_le_mul_of_nonneg_right hu Yp.le)⟩,v,hv,hq,?_⟩
  intro e he cheap
  have cheaper : (n : ℝ) * m / i ≤ n * Real.log Y := by
    have hi : 1 ≤ 20 * Real.log p * i := by linarith only [(div_lt_iff₀ hl).mp hil]
    rw [Yeq, div_le_iff₀ ip]
    simpa only [one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul_of_nonneg_right hi (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg m))
  apply lt_of_le_of_lt _ (h e he (cheap.trans cheaper))
  change _ ≤ Y ^ _
  rw [rpow_def_of_pos Yp, one_div, ← exp_log (pow_pos p0 _), ← exp_neg, exp_le_exp,
    Real.log_pow, Nat.cast_mul, Nat.cast_mul, Yeq]
  linarith only [mul_le_mul_of_nonneg_right h20.le
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg m)) hl.le)]

theorem Separation.onGood {x : FinPlace ℚ → QpBar p} {S : Set (FinPlace ℚ)}
    (h : Separation x S) {k : Type} [Field k] (X : FRep k (AbsGal ℚ))
    (hX : X.FinitelyRamified) : Separation x (Central.good p X) := by
  obtain ⟨C,hC,B,hB,δ,hd,H⟩ := h
  refine ⟨C,hC,B,hB,δ,hd,fun A hA => ?_⟩
  have hf : Set.Finite {v | ¬ X.UnramifiedAt v} := hX
  obtain ⟨u, hu⟩ := (hf.image (fun v => (v.p.val : ℝ))).bddAbove
  filter_upwards [H A hA, eventually_gt_atTop u, eventually_gt_atTop (p : ℝ)] with Y hY ulo plo E he
  apply (hY E he).trans
  rw [Nat.cast_le, farCount, farCount]
  apply Set.ncard_le_ncard _ ((finite_primes_le _).subset fun _ h => h.1.2)
  rintro q ⟨hq,v,-,rfl,hv⟩
  exact ⟨hq,v,⟨by exact_mod_cast (plo.trans_le hq.1).ne', by
    by_contra h
    exact (ulo.trans_le hq.1).not_ge (hu ⟨v,h,rfl⟩)⟩,rfl,hv⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
