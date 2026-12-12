module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.Sampling
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.GenericEtale
public import OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration.Concentration
import OAI.NumberTheory.Transcendence.PeriodBounds.PreimageBounds.Preimages
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic
import OAI.NumberTheory.Transcendence.Shared.PadicSpread


noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.PreimageBounds

open MapConcentration ReturnBounds MvPolynomial MahlerSampling Module Filter

variable {ι k : Type} [NontriviallyNormedField k]

/-- Reformulate with `Graph`. -/
lemma lifts {t : MapConcentration.Tree ι} {disk : Set (ι → k)} {m : ℕ}
    (h : t.Hits disk m) (y : ι → k) (hy : ∀ i, ‖y i‖ ≤ 2) :
    ∃ z : Fin m → ι → k, Function.Injective z ∧ ∀ j, z j ∈ disk ∧ Graph t (z j) y := by
  obtain ⟨z, inj, hz⟩ := h y hy
  exact ⟨z, inj, fun j => ⟨(hz j).1, isUnit_iff_ne_zero.mpr (hz j).2.1, (hz j).2.2⟩⟩

/-- Integral elements of house ≤ 2 satisfy the hits cutoff. -/
def SmallAt (k : Type) [NontriviallyNormedField k] : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (y : K), IsIntegral ℤ y →
    (∀ σ : K →+* ℂ, ‖σ y‖ ≤ 2) → ∀ σ : K →+* k, ‖σ y‖ ≤ 2

lemma small_complex : SmallAt ℂ := fun _ _ _ _ _ h => h

lemma small_ultra [IsUltrametricDist k] : SmallAt k := by
  intro K _ _ y hy _ σ
  exact (norm_le_one_of_integral (hy.map σ.toIntAlgHom)).trans (by norm_num)

variable [CharZero k] [IsAlgClosed k]

/-- At least m good lifts of each embedding. -/
lemma Drawn.mass {t : MapConcentration.Tree ι} {disk : Set (ι → k)} {m : ℕ}
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {x : ι → L} {y : ι → K}
    (d : Drawn t x y) (h : t.Hits disk m) (small : SmallAt k) :
    (m : ℝ) / finrank K L * finrank ℚ L ≤
      ({τ : L →+* k | τ ∘ x ∈ disk}).ncard := by
  choose z inj hz using fun σ : K →+* k =>
    lifts h (σ ∘ y) fun i => small K _ (d.integral i) (fun _ => d.small _ _) σ
  choose τ eq hx using fun σ i => d.lift σ _ (hz σ i).2
  let target := {ν : L →+* k | ν ∘ x ∈ disk}
  let f (p : Fin m × (K →+* k)) : target :=
    ⟨τ p.2 p.1, show τ _ _ ∘ x ∈ disk from (hx ..).symm ▸ (hz p.2 p.1).1⟩
  have hf : Function.Injective f := by
    rintro ⟨i, σ⟩ ⟨j, σ'⟩ e
    have lift : τ σ i = τ σ' j := congrArg Subtype.val e
    obtain rfl : σ = σ' := by rw [← eq σ i, lift, eq]
    have : i = j := inj σ (by rw [← hx, ← hx, lift])
    subst j; rfl
  rw [← finrank_mul_finrank ℚ K L, Nat.cast_mul, mul_comm (finrank ℚ K : ℝ),
    ← mul_assoc, div_mul_cancel₀ _ (by exact_mod_cast finrank_pos.ne')]
  have count := Nat.card_le_card_of_injective f hf
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_fin, NumberField.Embeddings.card] at count
  exact_mod_cast count

/-- Any window has height bound at least one and mass bound at most one. -/
lemma bounds {disk : Set (ι → k)} {H r : ℝ} (w : Window disk H r) :
    1 ≤ H ∧ r ≤ 1 := by
  obtain ⟨L, _, _, x, _, height, mass⟩ := w (MvPolynomial ι ℚ)
  refine ⟨(le_add_of_nonneg_right (Arith.affineHeight_nonneg _)).trans height, ?_⟩
  have pos : 0 < (finrank ℚ L : ℝ) := Nat.cast_pos.mpr finrank_pos
  rw [← mul_le_mul_iff_left₀ pos, one_mul]
  refine mass.trans (Nat.cast_le.mpr ?_)
  rw [← NumberField.Embeddings.card L k, ← Nat.card_eq_fintype_card]
  exact Set.ncard_le_card _

variable [Fintype ι]

/-- The quantitative window from any one many-hits map. -/
lemma window [MahlerHeightLaws] [GenericEtale] (sam : EtaleSamplingExists) (small : SmallAt k) (A : ℝ) :
    ∃ c > (0 : ℝ), ∀ (t : MapConcentration.Tree ι) (disk : Set (ι → k)) (m : ℕ), 0 < m →
      t.Light A → t.Hits disk m →
      ∃ ρ ∈ Set.Ioc (0 : ℝ) 1, ∃ H ≥ (1 : ℝ),
        Window disk H ρ ∧ H * m ≤ c * t.D ^ Nat.card ι * ρ := by
  obtain ⟨c, hc, cost⟩ := price (ι := ι) A
  refine ⟨c, hc, ?_⟩
  intro t disk m hm light hits
  obtain ⟨g, hg, cheap⟩ := cost t light
  obtain ⟨e, all_tests⟩ := draw (k := k) (t := t) sam fun y hy => by
    obtain ⟨z, _, hz⟩ := lifts hits y hy
    exact ⟨_, (hz ⟨0, hm⟩).2⟩
  have w : Window disk (c * t.D ^ Nat.card ι / e) ((m : ℝ) / e) := by
    intro T _ _ _ _
    obtain ⟨K, L, _, _, _, _, _, x, y, d, degree, avo, dom⟩ := all_tests T g hg
    rw [← degree]
    refine ⟨L, _, inferInstance, x, dom, ?_, d.mass hits small⟩
    rw [le_div_iff₀ (Nat.cast_pos.mpr finrank_pos), mul_comm]
    exact cheap K L x y d.integral d.small avo d.graph d.sep
  obtain ⟨one, le⟩ := bounds w
  have : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; norm_num at one)
  exact ⟨_, ⟨by positivity, le⟩, _, one, w, le_of_eq (by ring)⟩

lemma fine [MahlerHeightLaws] [GenericEtale] (sam : EtaleSamplingExists) (small : SmallAt k)
    (a : ι → k) (shade : ∀ ξ ∈ Set.Ioo (0 : ℝ) 1, Shade a ξ) : BallToWindow a := by
  intro ξ hξ η hη
  obtain ⟨A, hA, often⟩ := shade ξ hξ
  obtain ⟨c, hc, win⟩ := window (ι := ι) sam small A
  filter_upwards [often, eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr hη.2)).eventually (eventually_gt_atTop (2 * c * A))]
      with K tree hK big ball
  obtain ⟨t, m, hm, budget, light, hits⟩ := tree ball
  have hits' : t.Hits (omega a K) m := by
    have sub : omega a (2 * K) ⊆ omega a K :=
      Metric.ball_subset_ball (Real.exp_le_exp.mpr (by linarith only [hK]))
    intro y hy
    obtain ⟨z, inj, hz⟩ := hits y hy
    exact ⟨z, inj, fun j => ⟨sub (hz j).1, (hz j).2⟩⟩
  obtain ⟨ρ, hρ, H, one, w, cheap⟩ := win t _ m hm light hits'
  have pos := hρ.1
  -- Absorb the price constant and shade constant in the power gap.
  have fits : 2 * H < K ^ (1 - η) * ρ := by
    rw [← mul_lt_mul_iff_left₀ (Nat.cast_pos (α := ℝ) |>.mpr hm), mul_assoc]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left cheap (by norm_num)) ?_
    calc
      _ ≤ 2 * (c * (A * K ^ (1 - ξ) * m) * ρ) := by gcongr
      _ = (2 * c * A) * K ^ (1 - ξ) * ρ * m := by ring
      _ < K ^ (ξ - η) * K ^ (1 - ξ) * ρ * m := by gcongr
      _ = _ := by rw [← Real.rpow_add hK, show ξ - η + (1 - ξ) = 1 - η by ring]
  refine ⟨ρ, hρ, by linarith only [one, fits], ?_⟩
  intro T _ _ _ _
  obtain ⟨L, _, _, x, dom, height, mass⟩ := w T
  exact ⟨L, _, inferInstance, x, dom, height.trans (by linarith only [one, fits]), mass⟩

/-- Coarse tree: the map x ↦ 3x. -/
lemma coarse [MahlerHeightLaws] [GenericEtale] (sam : EtaleSamplingExists) :
    ∃ H > (0 : ℝ), ∃ r > (0 : ℝ), Window (Metric.ball (0 : ι → ℂ) 1) H r := by
  let t : MapConcentration.Tree ι :=
    { D := 1
      pos := Nat.one_pos
      f := fun j => j.elim 1 (fun i => C 3 * X i)
      deg := by
        rintro (_ | i)
        · simp
        · change (C 3 * X i : MvPolynomial ι ℤ).totalDegree ≤ 1
          exact (totalDegree_mul ..).trans (by rw [totalDegree_C, totalDegree_X, zero_add]) }
  have light : t.Light 3 := by
    classical
    rintro (_ | i) d
    · simp [t, coeff_one]
      split <;> simp [Real.exp_nonneg]
    · refine le_trans ?_ (Real.add_one_le_exp _)
      change ‖(C 3 * X i : MvPolynomial ι ℤ).coeff d‖ ≤ _
      rw [coeff_C_mul, coeff_X]
      split <;> norm_num [t, Int.norm_eq_abs]
  have hits : t.Hits (Metric.ball (0 : ι → ℂ) 1) 1 := by
    intro y hy
    refine ⟨fun _ i => y i / 3, fun _ _ _ => Subsingleton.elim .., fun _ => ⟨?_, ?_, ?_⟩⟩
    · rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one]
      intro i
      rw [norm_div, Complex.norm_ofNat]
      linarith only [hy i]
    · simp [t]
    · intro i
      simp [t]; ring
  obtain ⟨_, _, win⟩ := window (ι := ι) sam small_complex 3
  obtain ⟨r, hr, H, hH, w, _⟩ := win t _ _ Nat.one_pos light hits
  exact ⟨H, zero_lt_one.trans_le hH, r, hr.1, w⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.PreimageBounds

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

open PreimageBounds MapConcentration MahlerSampling

public theorem WindowComplex.of_prerequisites :
    MahlerHeightLaws → GenericEtale → EtaleSamplingExists → ComplexMapConcentration → WindowComplex := by
  intro _ _ sam shade ι _ _ a
  exact fine sam small_complex a (shade ι a)

public theorem WindowPadic.of_prerequisites :
    MahlerHeightLaws → GenericEtale → EtaleSamplingExists → PadicMapConcentration → WindowPadic := by
  intro _ _ sam shade p _ ι _ _ a ha
  exact fine sam small_ultra a (shade p ι a ha)

public theorem WindowCoarse.of_prerequisites :
    MahlerHeightLaws → GenericEtale → EtaleSamplingExists → WindowCoarse := by
  intro _ _ sam ι _ _
  exact coarse sam

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
