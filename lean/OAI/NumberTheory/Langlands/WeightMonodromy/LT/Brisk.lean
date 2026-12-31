module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.Theorem
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Smooth.SmoothAPI

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT

open Filter
open scoped ContDiff

/-- thm:smooth. Strengthening: coefficient of a just 1; through first-order bounds enough. -/
def Brisk : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (f : AbsGal ℚ → QpBar p),
    FrobeniusFunction f → (∀ j : ℕ, ⇑(cycloPow ℚ p j) ∉ translateSpan f) →
    ∀ (ι : AlgClosure ℚ →+* QpBar p) (E : IntermediateField ℚ (AlgClosure ℚ))
      (t : FinPlace ℚ → E) (m : ℕ) (C β : ℝ),
      FiniteDimensional ℚ E → 0 < m → 0 ≤ β →
      (∀ᶠ v in cofinite, f v.aFrob = ι (t v) ∧
        IsIntegral ℤ (m * t v : E) ∧
        AllNormLe (t v) (C * (v.q : ℝ) ^ β)) →
      ∀ a : ℝ, 0 ≤ a → ∀ (R : ℝ) (φ : ℝ → ℝ → ℂ),
        (∀ᶠ X in atTop, ContDiff ℝ ∞ (φ X) ∧ Function.support (φ X) ⊆ Set.Icc (-R) R) →
        (∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop, ∀ j ≤ 1, ∀ t,
          ‖iteratedDeriv j (φ X) t‖ ≤ X ^ (a+ε)) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop, ∀ σ : E →+* ℂ,
          ‖∑' v : FinPlace ℚ, ((Real.log v.q : ℂ) / v.q) * σ (t v) *
            φ X (Real.log (v.q / X))‖ ≤ X ^ (β - 1/2 + a + ε)

namespace Brisk

open Real

lemma fixed (smooth : Smooth)
    {p : ℕ} [Fact p.Prime] (f : AbsGal ℚ → QpBar p)
    (hf : FrobeniusFunction f) (hn : ∀ j : ℕ, ⇑(cycloPow ℚ p j) ∉ translateSpan f)
    (ι : AlgClosure ℚ →+* QpBar p) (E : IntermediateField ℚ (AlgClosure ℚ))
    (t : FinPlace ℚ → E) (m : ℕ) (C β : ℝ)
    [FiniteDimensional ℚ E] (hm : 0 < m) (hb : 0 ≤ β)
    (h : ∀ᶠ v in cofinite, f v.aFrob = ι (t v) ∧
        IsIntegral ℤ (m * t v : E) ∧ AllNormLe (t v) (C * (v.q : ℝ) ^ β))
    (σ : E →+* ℂ) (ψ : ℝ → ℂ) (R : ℝ)
    (d : ContDiff ℝ ∞ ψ) (s : Function.support ψ ⊆ Set.Icc (-R) R)
    (ε : ℝ) (e : 0 < ε) :
    ∀ᶠ X in atTop,
      ‖∑' v : FinPlace ℚ, ((Real.log v.q : ℂ) / v.q) * σ (t v) *
        ψ (Real.log (v.q / X))‖ ≤ X ^ (β - 1/2 + ε) := by
  have c : HasCompactSupport ψ := .of_support_subset_isCompact isCompact_Icc s
  have bound (j : ℕ) (a : ℝ) (ha : 0 < a) :
      ∀ᶠ X in atTop, ∀ x, ‖iteratedDeriv j ψ x‖ ≤ X ^ a := by
    have aux (n : ℕ) : HasCompactSupport (iteratedDeriv n ψ) := by
      induction n with
      | zero => simpa
      | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
    obtain ⟨D, b⟩ := (aux j).exists_bound_of_continuous (d.continuous_iteratedDeriv _
      (by exact_mod_cast (show (j : ℕ∞) ≤ ⊤ from le_top)))
    filter_upwards [(tendsto_rpow_atTop ha).eventually (eventually_ge_atTop D)] with X q x
    exact (b x).trans q
  let := σ.toAlgebra
  let τ : AlgClosure ℚ →ₐ[E] ℂ := IsAlgClosed.lift
  have eq (z : E) : σ z = τ.toRingHom z := (τ.commutes z).symm
  simp only [eq]
  refine (smooth f hf hn ι E (fun v => t v) m C β inferInstance hm hb ?_
    R (fun _ => ψ) (Eventually.of_forall fun _ => ⟨d, s⟩) bound ε e).mono fun _ q => q _
  filter_upwards [h] with v hv
  refine ⟨(t v).2, hv.1, ?_, hv.2.2.map E.val⟩
  simpa using hv.2.1.map E.val

private lemma absorbs (C : ℝ) (P : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, C * (1+x)^P ≤ exp (δ*x) := by
  have h := ((isLittleO_pow_exp_pos_mul_atTop P hd).const_mul_left (C * exp δ)).bound
    (by norm_num : (0:ℝ)<1)
  filter_upwards [(tendsto_atTop_add_const_left _ 1 tendsto_id).eventually h] with x hx
  change ‖C * exp δ * (1+x)^P‖ ≤ 1 * ‖exp (δ * (1+x))‖ at hx
  rw [one_mul, norm_eq_abs, norm_eq_abs, abs_of_pos (exp_pos _), mul_add, mul_one, exp_add] at hx
  apply le_of_mul_le_mul_left _ (exp_pos δ)
  convert le_trans (le_abs_self _) hx using 1
  ring

private def ball (R : ℝ) : Set (ℝ → ℂ) :=
  {ψ | ContDiff ℝ ∞ ψ ∧ Function.support ψ ⊆ Set.Icc (-R) R ∧
    ∀ j ≤ 1, ∀ t, ‖iteratedDeriv j ψ t‖ ≤ 1}

private lemma scale {ψ : ℝ → ℂ} {R c : ℝ}
    (d : ContDiff ℝ ∞ ψ) (s : Function.support ψ ⊆ Set.Icc (-R) R)
    (hc : 0 < c)
    (b : ∀ j ≤ 1, ∀ t, ‖iteratedDeriv j ψ t‖ ≤ c) :
    (c : ℂ)⁻¹ • ψ ∈ ball R := by
  refine ⟨?_, ?_, fun j hj t => ?_⟩
  · exact contDiff_const.mul d
  · intro x hx
    exact s (right_ne_zero_of_mul (show (c : ℂ)⁻¹ * ψ x ≠ 0 from hx))
  have h : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast (show (j : ℕ∞) ≤ ⊤ from le_top)
  rw [iteratedDeriv_const_smul ((d.of_le h).contDiffAt), norm_smul, norm_inv,
    Complex.norm_real, norm_of_nonneg hc.le, inv_mul_le_iff₀ hc, mul_one]
  exact b j hj t

open Frequency

private lemma family (R : ℝ) : Family (ball R) where
  support := ⟨max R 0, le_max_right .., fun _ h => (h.2.1).trans
    (Set.Icc_subset_Icc (neg_le_neg (le_max_left ..)) (le_max_left ..))⟩
  smooth _ h := h.1
  bound n hn := ⟨1, by norm_num, fun _ h => h.2.2 n hn⟩

theorem Error_of_D (smooth : Smooth) (D : DGeneral)
    {p : ℕ} [Fact p.Prime] (f : AbsGal ℚ → QpBar p)
    (hf : FrobeniusFunction f) (hn : ∀ j : ℕ, ⇑(cycloPow ℚ p j) ∉ translateSpan f)
    (ι : AlgClosure ℚ →+* QpBar p) (E : IntermediateField ℚ (AlgClosure ℚ))
    (t : FinPlace ℚ → E) (m : ℕ) (C β : ℝ)
    [FiniteDimensional ℚ E] (hm : 0 < m) (hb : 0 ≤ β)
    (h : ∀ᶠ v in cofinite, f v.aFrob = ι (t v) ∧
        IsIntegral ℤ (m * t v : E) ∧ AllNormLe (t v) (C * (v.q : ℝ) ^ β))
    (σ : E →+* ℂ) {Φ : Set (ℝ → ℂ)} (family : Family Φ) :
    Error Φ (β - 1/2) (signal fun v => σ (t v)) := by
  have qpos (v : FinPlace ℚ) : (0:ℝ) < v.q := by exact_mod_cast zero_lt_one.trans v.one_lt_q
  have : NumberField E := { }
  obtain ⟨R, _, sf⟩ := family.support
  let b (v : FinPlace ℚ) := σ (t v)
  have data : Data β b (ι.comp E.val.toRingHom) σ f := by
    refine ⟨hf.continuous, hf.central, hf.finite, hf.finitelyRamified, ?_, ?_⟩
    · refine ⟨max 1 C, le_trans zero_le_one (le_max_left ..), ?_⟩
      filter_upwards [h] with v hv
      exact le_trans (hv.2.2.map σ).norm_le (by gcongr; exact le_max_right ..)
    · refine ⟨m, hm, 1 + β + |C|, by linarith [abs_nonneg C], ?_⟩
      filter_upwards [h] with v hv
      refine ⟨t v, hv.2.1, hv.1, rfl, fun τ => ?_⟩
      have q : 0 ≤ log v.q := log_nonneg (by exact_mod_cast v.one_lt_q.le)
      rw [log_le_iff_le_exp (by positivity)]
      refine max_le (one_le_exp (by positivity)) (le_trans (hv.2.2.map τ).norm_le ?_)
      rw [rpow_def_of_pos (qpos v)]
      calc
        _ ≤ exp |C| * exp (log v.q * β) := by
          gcongr
          exact (le_abs_self C).trans (add_one_le_exp _ |>.trans' (by linarith))
        _ ≤ _ := by rw [← exp_add, exp_le_exp]; nlinarith [abs_nonneg C]
  have prem : Premise Φ β b := by
    intro ψ hψ u δ hd
    let χ (y : ℝ) := Complex.exp (Complex.I * u * y) * ψ y
    have diff : ContDiff ℝ ∞ χ := by
      exact ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp).mul (family.smooth ψ hψ)
    have supp : Function.support χ ⊆ Set.Icc (-R) R :=
      fun y hy => sf ψ hψ (right_ne_zero_of_mul (show _ * ψ y ≠ 0 from hy))
    filter_upwards [tendsto_exp_atTop.eventually
      (fixed smooth f hf hn ι E t m C β hm hb h σ χ R diff supp δ hd)] with x hx
    rw [rpow_def_of_pos (exp_pos _), log_exp, mul_comm x] at hx
    convert hx using 2
    apply tsum_congr
    intro v
    rw [log_div (qpos v).ne' (exp_pos _).ne', log_exp]
    dsimp [χ, b]
    push_cast
    ring
  exact D _ _ _ _ _ _ _ _ family data prem

theorem of_D (smooth : Smooth) (D : DGeneral) : Brisk := by
  intro p _ f hf hn ι E t m C β hE hm hb h a _ R φ d rate ε e
  have : FiniteDimensional ℚ E := hE
  have qpos (v : FinPlace ℚ) : (0:ℝ) < v.q := by exact_mod_cast zero_lt_one.trans v.one_lt_q
  have : NumberField E := { }
  rw [eventually_all]
  intro σ
  let b (v : FinPlace ℚ) := σ (t v)
  obtain ⟨B, P, _, err⟩ := Error_of_D smooth D f hf hn ι E t m C β hm hb h σ (family R)
  let δ := ε/2
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [eventually_ge_atTop 1, d, rate δ hd, tendsto_log_atTop.eventually
    (absorbs (B * (1+log (2 + |(0:ℝ)|))) P hd)] with X X1 hdφ bφ absorb
  have xpos : 0 < X := by linarith
  let c := X ^ (a+δ)
  have hc : 0 < c := by unfold c; positivity
  let ψ := (c : ℂ)⁻¹ • φ X
  have hψ : ψ ∈ ball R := scale hdφ.1 hdφ.2 hc bφ
  convert show ‖(c : ℂ) * signal b ψ 0 (log X)‖ ≤ _ from ?_ using 2
  · unfold signal
    rw [← tsum_mul_left]
    apply tsum_congr
    intro v
    rw [log_div (qpos v).ne' xpos.ne']
    dsimp [b, ψ]
    push_cast
    simp only [mul_zero, zero_mul, Complex.exp_zero, mul_one]
    have : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    field_simp
  rw [norm_mul, Complex.norm_real, norm_of_nonneg hc.le]
  refine le_trans (mul_le_mul_of_nonneg_left
    ((err ψ hψ 0 _ (log_nonneg X1)).trans
      (mul_le_mul_of_nonneg_right absorb (exp_pos _).le)) hc.le) ?_
  unfold c δ
  rw [rpow_def_of_pos xpos, rpow_def_of_pos xpos, ← exp_add, ← exp_add]
  exact le_of_eq (by congr 1; ring)

end Brisk
end OAI.NumberTheory.Langlands.WeightMonodromy.LT
