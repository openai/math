module

public import OAI.ArithmeticGeometry.Langlands.WeilHeightFacts.WeilHeightAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Split.Gather

/-! Arithmetic estimates in absolute logarithmic Weil height. -/

public section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Split

open ArithmeticGeometry.Langlands

open _root_.NumberField WeilHeightFacts Real

private lemma descend {K : Type} [Field K] [CharZero K]
    (E : IntermediateField ℚ K) (y : E) (d : ℕ) (h : IsIntegral ℤ (d * (y : K))) :
    IsIntegral ℤ (d*y) := by
  apply (isIntegral_algHom_iff (E.val.restrictScalars ℤ) (RingHom.injective _)).mp
  rw [map_mul,map_natCast]
  exact h

lemma smallHeight [WeilHeightFacts] {K : Type} [Field K] [NumberField K]
    {x : K} {C : ℝ} (c : 0 ≤ C)
    (h : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ ≤ exp C)
    {d : ℕ} (pos : 0 < d) (b : ↑d ≤ exp C) (u : IsIntegral ℤ (d*x)) :
    weilHeight x ≤ 3*C := by
  have hh : house (d*x) ≤ exp (C+C) := by
    refine (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr fun σ => ?_
    change ‖σ _‖ ≤ _
    rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast,exp_add]
    exact mul_le_mul b (h σ.toRatAlgHom) (norm_nonneg _) (exp_pos _).le
  rw [show x = d*x/d by rw [mul_comm, mul_div_cancel_right₀ _ (by exact_mod_cast pos.ne')]]
  refine (weilHeight_div_le (Algebra.IsAlgebraic.isAlgebraic _)
    (Algebra.IsAlgebraic.isAlgebraic _)).trans ?_
  rw [weilHeight_natCast,show 3*C = (C+C)+C by ring]
  refine add_le_add ((weilHeight_le_house u).trans ?_)
    ((log_le_iff_le_exp (by positivity)).mpr b)
  exact (log_le_iff_le_exp (lt_max_of_lt_left zero_lt_one)).mpr
    (max_le (one_le_exp (by positivity)) hh)

lemma Nice.small [WeilHeightFacts] {K : Type} [NormedField K] [CharZero K]
    {s : Nat.Primes → Set K} (hs : Nice s) :
    ∃ (E : IntermediateField ℚ K) (C d : ℕ) (exc : Set Nat.Primes),
      FiniteDimensional ℚ E ∧ 0 < C ∧ 0 < d ∧ Light exc ∧
      ∀ p x, x ∈ s p → ∃ y : E, (y : K) = x ∧
        weilHeight y ≤ C * (1 + log p.val)^C ∧
        (p ∉ exc → IsIntegral ℤ (d*y)) := by
  obtain ⟨E,C,m,d,exc,f,c,pos,j,h⟩ := hs
  obtain ⟨N,b⟩ := exists_nat_gt (3*C)
  refine ⟨E,max N m,d,exc,f,?_,pos,j,?_⟩
  · have : 0 < (N:ℝ) := by linarith
    exact lt_max_of_lt_left (by exact_mod_cast this)
  intro p x hx
  obtain ⟨⟨y,rfl,g,e,epos,eb,eu⟩,du⟩ := h p x hx
  refine ⟨y,rfl,?_,fun hp => descend E y d (du hp)⟩
  change _ ≤ (max N m : ℕ) * (1 + PNT.primes.L p)^max N m
  have lp := PNT.primes.L_pos p
  have : NumberField E := ⟨⟩
  apply le_trans (smallHeight (by positivity) g epos eb (descend _ _ _ eu))
  rw [← mul_assoc]
  gcongr
  · exact b.le.trans (Nat.cast_le.mpr (le_max_left ..))
  · linarith
  · exact le_max_right ..

end OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Split
