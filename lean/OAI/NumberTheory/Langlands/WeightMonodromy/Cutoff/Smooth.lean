module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Smooth.SmoothAPI
public import OAI.NumberTheory.Langlands.PNT.Ideals
import OAI.NumberTheory.Langlands.WeightMonodromy.Cutoff.Unsmooth
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Less smooth prime sums

Reduce a sharp-cutoff power saving over ℚ to the smooth estimate
with subpower test derivatives. Generality: allow twist and changes
on finitely many primes.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Cutoff

open Filter Real PNT
open scoped Topology ContDiff

noncomputable section

private theorem bounded {ι : Type} (w : ι → ℂ) {C : ℝ} (h : ∀ᶠ i in cofinite, ‖w i‖ ≤ C) :
    ∃ B > 0, ∀ i, ‖w i‖ ≤ B := by
  have h' : {i | ¬ ‖w i‖ ≤ C}.Finite := h
  obtain ⟨D,hD⟩ := (h'.image (fun i => ‖w i‖)).bddAbove
  refine ⟨max 1 (max C D), by positivity, fun i => le_max_of_le_right ?_⟩
  by_cases hi : ‖w i‖ ≤ C
  · exact le_max_of_le_left hi
  · exact le_max_of_le_right (hD ⟨i,hi,rfl⟩)

private def test (a : ℝ → ℝ) (β X t : ℝ) : ℂ :=
  ((cutoff (width (a (log X)) (log X)) t * (exp ((1-β)*t) : ℝ) : ℝ) : ℂ)

private theorem valid {a : ℝ → ℝ} (ha : ∀ T, 0 ≤ a T) (hta : Tendsto a atTop (𝓝 0)) (β : ℝ) :
    (∀ᶠ X in atTop, ContDiff ℝ ∞ (test a β X) ∧
      Function.support (test a β X) ⊆ Set.Icc (-2) 2) ∧
    (∀ j : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop, ∀ t,
      ‖iteratedDeriv j (test a β X) t‖ ≤ X ^ ε) := by
  let φ := fun T => cutoff (width (a T) T) * fun t => exp ((1-β)*t)
  have h : Test φ := cutoff_test (by fun_prop) a ha hta
  let L := Complex.ofRealCLM
  refine ⟨.of_forall fun X => ⟨L.contDiff.comp (h.smooth _), fun t ht => ?_⟩,
    fun j ε hε => ?_⟩
  · have : t ∈ Function.support (φ (log X)) := by
      exact fun he => ht (by change L (φ _ _) = _; rw [he,map_zero])
    exact ⟨(h.supp _ this).1,(h.supp _ this).2.trans (by norm_num)⟩
  · filter_upwards [tendsto_log_atTop.eventually (h.bound j ε hε),
      eventually_gt_atTop 0] with X hb hX t
    have e : iteratedDeriv j (L ∘ φ (log X)) t =
        ((iteratedDeriv j (φ (log X)) t : ℝ) : ℂ) := by
      rw [iteratedDeriv, L.iteratedFDeriv_comp_left (h.smooth _).contDiffAt
        (by exact_mod_cast le_top)]
      rfl
    change ‖iteratedDeriv j (L ∘ φ (log X)) t‖ ≤ _
    rw [e, Complex.norm_real, rpow_def_of_pos hX, mul_comm]
    exact hb t

private def sum (z : FinPlace ℚ → ℂ) (a : ℝ → ℝ) (β X : ℝ) : ℂ :=
  ∑' v : FinPlace ℚ, ((log v.q : ℂ) / v.q) * z v * test a β X (log (v.q / X))

private theorem rescale {z w : FinPlace ℚ → ℂ} {β : ℝ}
    (hz : ∀ᶠ v in cofinite, z v = exp (β*log v.q) • w v)
    {a : ℝ → ℝ} (ha : ∀ T, 0 ≤ a T) :
    ∀ᶠ T in atTop, (exp ((1-β)*T) : ℂ) * sum z a β (exp T) =
      packet (ideals ℚ) w T (width (a T) T) := by
  have he : {v | z v ≠ exp (β*log v.q) • w v}.Finite := hz
  obtain ⟨D,hD⟩ := (he.image fun v => log v.q).bddAbove
  filter_upwards [eventually_gt_atTop (D+2)] with T hT
  rw [sum, ←tsum_mul_left, packet, ←tsum_eq_sum (L := .unconditional _)]
  · refine tsum_congr fun v => ?_
    have hp : 0 < (v.q : ℝ) := by exact_mod_cast v.one_lt_q.trans' Nat.zero_lt_one
    have hn : (v.q : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    change _ = cutoff (width (a T) T) (log v.q - T) • log v.q • w v
    rw [test, log_div hp.ne' (exp_pos _).ne', log_exp]
    by_cases hh : z v = exp (β*log v.q) • w v
    · have e : (exp ((1-β)*T) : ℂ) * (exp (β*log v.q) : ℂ) *
          (exp ((1-β)*(log v.q - T)) : ℂ) = v.q := by
        rw [←Complex.ofReal_mul, ←Complex.ofReal_mul, ←exp_add, ←exp_add,
          show (1-β)*T + β*log v.q + (1-β)*(log v.q - T) = log v.q from by ring, exp_log hp, Complex.ofReal_natCast]
      rw [hh, Complex.ofReal_mul]
      simp only [Complex.real_smul]
      field_simp
      linear_combination (w v * (log v.q : ℂ) *
        (cutoff (width (a T) T) (log v.q - T) : ℂ))*e
    · have : log v.q ≤ D := hD ⟨v,hh,rfl⟩
      rw [cutoff_zero (width_mem (ha T) T) (fun h => by linarith [h.1])]
      simp
  · intro v hv
    rw [Size.mem_through, ← (ideals ℚ).exp_L, exp_le_exp] at hv
    rw [cutoff_zero (width_mem (ha T) T) (fun h => hv (sub_nonpos.mp h.2)), zero_smul]

public theorem of_smooth (h : LT.Smooth)
    {p : ℕ} [Fact p.Prime] {f : AbsGal ℚ → QpBar p}
    (hf : FrobeniusFunction f) (hj : ∀ j : ℕ, ⇑(cycloPow ℚ p j) ∉ translateSpan f)
    {ι : AlgClosure ℚ →+* QpBar p} {E : IntermediateField ℚ (AlgClosure ℚ)}
    {t : FinPlace ℚ → AlgClosure ℚ} {m : ℕ} {C β : ℝ}
    (hE : FiniteDimensional ℚ E) (hm : 0 < m) (hβ : 0 ≤ β)
    (ht : ∀ᶠ v in cofinite, t v ∈ E ∧ f v.aFrob = ι (t v) ∧
      IsIntegral ℤ (m * t v) ∧ AllNormLe (t v) (C * (v.q : ℝ) ^ β))
    (σ : AlgClosure ℚ →+* ℂ) {w : FinPlace ℚ → ℂ}
    (hz : ∀ᶠ v in cofinite, σ (t v) = exp (β*log v.q) • w v) :
    ∃ b ∈ Set.Ioo (0 : ℝ) 1, ∃ D > 0, ∀ Y : ℝ, 1 ≤ Y →
      ‖(ideals ℚ).theta w Y‖ ≤ D * Y ^ b := by
  have hw : ∀ᶠ v in cofinite, ‖w v‖ ≤ C := by
    filter_upwards [ht,hz] with v ht hz
    have hb := (ht.2.2.2.map σ).norm_le
    rw [hz, norm_smul, Real.norm_of_nonneg (exp_pos _).le, rpow_def_of_pos
      (by exact_mod_cast v.one_lt_q.trans' Nat.zero_lt_one), mul_comm (log _) _, mul_comm C] at hb
    exact le_of_mul_le_mul_left hb (exp_pos _)
  obtain ⟨B,hB,hw⟩ := bounded _ hw
  have hi : Function.Injective (ideals ℚ).q := by
    intro v v' e
    refine FinPlace.p_injective (Subtype.ext ?_)
    rw [←v.q_rat, ←v'.q_rat]
    exact e
  refine unsmooth _ _ hi hB hw (d := 1/4) (by constructor <;> norm_num) ?_
  intro a ha hta
  obtain ⟨h₁,h₂⟩ := valid ha hta β
  have sm := h f hf hj ι E t m C β hE hm hβ ht _ _ h₁ h₂ (1/4) (by norm_num)
  filter_upwards [tendsto_exp_atTop.eventually sm, rescale (z := fun v => σ (t v)) hz ha]
    with T ht e
  rw [←e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
  refine le_trans (mul_le_mul_of_nonneg_left (ht σ) (exp_pos _).le) (le_of_eq ?_)
  rw [rpow_def_of_pos (exp_pos _), log_exp, ←exp_add]
  congr 1
  ring

end

end OAI.NumberTheory.Langlands.WeightMonodromy.Cutoff
