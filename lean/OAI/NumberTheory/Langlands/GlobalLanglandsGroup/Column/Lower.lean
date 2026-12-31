module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.WaveTotal
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Column.ColumnBand
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.MassRatio
import OAI.NumberTheory.Langlands.MGL.BasicMap
import OAI.NumberTheory.Langlands.BasicTop

/-!
# Wave lower bound

Modulate the row test by a column. The last-row Fourier coefficient
can stay large for arbitrarily negative log determinant norm. In
bands, sample these modulations using the Dirichlet argument. Deduce
the lower-vs-upper mass gap provided control on reflected masses.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Column

open GroupTheory.Langlands

open Filter _root_.MeasureTheory Multiplicative Topology MGL
open scoped ENNReal Pointwise

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
  {ψ : AddCharacter (Adele F)} {W : MGL n (Adele F) → ℂ}

local notation "G" => MGL n (Adele F)
local notation "A" => Fin n → Adele F
local notation "Γ" => (MGL n F ⧸ unip n F)

/-- Input conditions on a row test. -/
structure Lower (W : G → ℂ) (Φ : A → ℂ) : Prop where
  continuous : Continuous Φ
  summable (g) : Summable (fun γ : Γ =>
    ‖W (rat (leftOut γ) * g) * Φ (lastRow (rat (leftOut γ) * g))‖)
  mirabolic : Continuous (mirabolicW W)
  hit : ∃ g, mirabolicW W (centered g) * Φ (limit F • lastRow (centered g)) ≠ 0

variable {Φ : (Fin n → Adele F) → ℂ}

/-- Modulated row test. -/
def modulate (ψ : AddCharacter (Adele F)) (Φ : A → ℂ) (y : A) (z : A) : ℂ :=
  Φ z * (ψ (z ⬝ᵥ y) : ℂ)

private def coeff (W : G → ℂ) (Φ : A → ℂ) (g : G) (γ : Γ) : ℂ :=
  W (rat (leftOut γ) * g) * Φ (lastRow (rat (leftOut γ) * g))

private lemma theta_modulate (y : A) (g : G) :
    theta W (modulate ψ Φ y) g =
      ∑' γ, coeff W Φ g γ * (row ψ (lastRow (leftOut γ)) (col g y) : ℂ) := by
  refine tsum_congr fun γ => ?_
  have h : lastRow (rat (leftOut γ)) =
      fun i => algebraMap F (Adele F) (lastRow (leftOut γ) i) :=
    lastRow_map _ _
  beta_reduce
  rw [coeff, modulate, row_apply, col_apply, ← h, Matrix.dotProduct_mulVec,
    ← lastRow_mul, mul_assoc]

private lemma coeff_last [DecidableEq (Fin n → F)] (g : G) :
    (∑' γ, if lastRow (leftOut γ) = eLast n F then coeff W Φ g γ else 0) =
    mirabolicW W g * Φ (lastRow g) := by
  rw [mirabolicW, ← tsum_mul_right]
  refine tsum_congr fun γ => ?_
  by_cases h : leftOut γ ∈ mirab n F
  · have hr : rat (leftOut γ) ∈ mirab n (Adele F) := map_mem_mirab _ h
    rw [ite_eq_left h, ite_eq_left (mem_mirab.mp h), coeff, lastRow_mul, mem_mirab.mp hr]
    rfl
  · rw [ite_eq_right h, ite_eq_right (mem_mirab.not.mp h), zero_mul]

lemma row_scalar (z : Idele F) (g : G) :
    lastRow (g * scalar (Fin n) z) = z.val • lastRow g := by
  rw [lastRow_mul]
  exact funext fun i => (Matrix.vecMul_diagonal _ (fun _ => z.val) i).trans (mul_comm _ _)

lemma mirabolic_split (hW : WaveInput ψ W) (t : Multiplicative ℝ) (g : G) :
    ‖mirabolicW W (split n F t * g)‖ₑ = ‖mirabolicW W g‖ₑ := by
  obtain ⟨c, hc, he⟩ := hW.central (splitUnit n F t)
  have : mirabolicW W (split n F t * g) = c * mirabolicW W g := by
    rw [mirabolicW, mirabolicW, ← tsum_mul_left]
    refine tsum_congr fun γ => ?_
    rw [← (split_commute t _).left_comm]
    split
    · exact he _
    · rw [mul_zero]
  rw [this, enorm_mul, ← ofReal_norm c, hc, ENNReal.ofReal_one, one_mul]

private lemma countable_Γ : Countable Γ := by
  have := countable_numberField F
  have : Countable (Matrix (Fin n) (Fin n) F) := inferInstanceAs (Countable (_ → _ → F))
  have : Countable (MGL n F) := Units.val_injective.countable
  exact (leftMk_surjective _).countable

private lemma Lower.measurable (h : Lower W Φ) (hW : WaveInput ψ W) (t : ℝ) (k : ℕ) :
    Measurable fun w : A × ℝ × G =>
      wave W (modulate ψ Φ (sample t k w.1)) w.2.1 w.2.2 := by
  have : Countable Γ := countable_Γ
  refine Measurable.tsum fun γ => ?_
  have hg : Continuous fun w : A × ℝ × G =>
      rat (leftOut γ) * (split n F (ofAdd w.2.1) * centered w.2.2) :=
    continuous_const.mul ((continuous_split.comp continuous_snd.fst).mul
      (continuous_centered.comp continuous_snd.snd))
  have hl := continuous_lastRow.comp hg
  exact ((hW.good.continuous.comp hg).mul
    ((h.continuous.comp hl).mul (continuous_subtype_val.comp (ψ.continuous.comp
      (hl.dotProduct ((continuous_sample t k).comp continuous_fst)))))).measurable

variable [NeZero n]

local notation "term" => fun (g : G) => mirabolicW W g * Φ (lastRow g)
local notation "S" x:max => split n F (ofAdd x)

private lemma region_aux {α β : Type} [TopologicalSpace α] [TopologicalSpace β]
    [LocallyCompactSpace β] {f : α × β → ℂ} (hf : Continuous f)
    {d : α} {g : β} (hg : f (d,g) ≠ 0)
    {u : ℝ → α} (hu : Tendsto u atBot (𝓝 d)) :
    ∃ B : Set β, IsCompact B ∧ (∃ g, B ∈ 𝓝 g) ∧
      ∃ c : ℝ≥0∞, c ≠ 0 ∧ ∀ᶠ x : ℝ in atBot, ∀ g ∈ B, c ≤ ‖f (u x,g)‖ₑ ^ 2 := by
  obtain ⟨c, hc, hc'⟩ := exists_between (enorm_pos.mpr hg)
  have hm := (hf.tendsto (d,g)).enorm.eventually (le_mem_nhds hc')
  rw [nhds_prod_eq] at hm
  obtain ⟨s, hs, B, hB, hh⟩ := mem_prod_iff.mp hm
  obtain ⟨K, hK, hK', hKB⟩ :=
    exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hB)
  refine ⟨K, hK, ⟨_, mem_interior_iff_mem_nhds.mp hK'⟩, c^2, pow_ne_zero _ hc.ne', ?_⟩
  filter_upwards [hu.eventually_mem hs] with x hx g' hg'
  exact pow_le_pow_left' (hh (show (u x,g') ∈ s ×ˢ B from ⟨hx, interior_subset (hKB hg')⟩)) _

omit [NeZero n] in
private lemma term_split (hW : WaveInput ψ W) (Φ : A → ℂ) (x : ℝ) (g : G) :
    ‖mirabolicW W (S x * g) * Φ (lastRow (S x * g))‖ₑ =
      ‖mirabolicW W g * Φ ((D n F x).val • lastRow g)‖ₑ := by
  rw [enorm_mul, mirabolic_split hW, (split_commute _ _).eq, show S x =
    scalar (Fin n) (D n F x) from rfl, row_scalar, ← enorm_mul]

private lemma Lower.region (h : Lower W Φ) (hW : WaveInput ψ W) :
    ∃ B : Set G, IsCompact B ∧ (∃ g, B ∈ 𝓝 g) ∧
      ∃ c : ℝ≥0∞, c ≠ 0 ∧ ∀ᶠ x : ℝ in atBot, ∀ g ∈ B,
        c ≤ ‖(term) (S x * centered g)‖ₑ ^ 2 := by
  obtain ⟨g, hg⟩ := h.hit
  beta_reduce
  simp only [term_split hW]
  have hc : Continuous (fun w : Adele F × G => centered w.2) :=
    continuous_centered.comp continuous_snd
  have hf : Continuous (fun w : Adele F × G =>
      mirabolicW W (centered w.2) * Φ (w.1 • lastRow (centered w.2))) :=
    (h.mirabolic.comp hc).mul
      (h.continuous.comp (continuous_fst.smul (continuous_lastRow.comp hc)))
  exact region_aux hf (g := g) hg (D_limit n F)

/-- Reflected mass upper bound condition. -/
def Upper (a' : A → ℝ → G → ℂ) : Prop :=
  ∀ Z : Set A, IsCompact Z → ∀ N ≥ 2, ∀ᶠ p : ℝ in atTop,
    ∃ d : ℝ≥0∞, d ≠ ⊤ ∧ ∀ i : ℕ, ∀ k ∈ Finset.Icc 1 (N^i), ∀ z ∈ Z,
      mass (autoMeasure n F) (a' (sample (rate n F N*i) k z)) p ≤
        d * ENNReal.ofReal (Real.exp (p * (rate n F N*i)))

/-- Passing from the column bounds to a mass gap. -/
lemma Lower.gap [Measure.IsOpenPosMeasure (autoMeasure n F)]
    (h : Lower W Φ) (hW : WaveInput ψ W) (hF : CoverInput F)
    {a' : A → ℝ → G → ℂ} (hu : Upper a') :
    ∀ᶠ b : ℝ in atTop, ∀ C : ℝ≥0∞, C ≠ ⊤ → ∃ y : A,
      MassGap (wave W (modulate ψ Φ y)) (a' y) (1-2*b) (1+2*b) C := by
  classical
  have : Countable Γ := countable_Γ
  let ν : Measure A := Measure.addHaar
  obtain ⟨B, hB, ⟨_, hBg⟩, c, hc, hl⟩ := h.region hW
  obtain ⟨K, hK, hK0, N, hN, hG⟩ :=
    exists_good hW.global hF (hB.image continuous_centered)
  let Z := K-K-K+K
  have hz : IsCompact Z := by
    simp only [Z, sub_eq_add_neg]
    exact ((hK.add hK.neg).add hK.neg).add hK
  let r := rate n F N
  suffices hl' : ∀ᶠ i : ℕ in atTop, ∀ x ∈ Set.Icc (-(r+1)*i-1) (-(r+1)*i), ∀ g ∈ B,
      ν K * c ≤ ∑ k ∈ Finset.Icc 1 (N^i), ∫⁻ z in Z,
        ‖wave W (modulate ψ Φ (sample (r*i) k z)) x g‖ₑ ^ 2 ∂ν by
    filter_upwards [mass_ratio (autoMeasure n F) ν hz.measurableSet
      hz.measure_lt_top.ne hB.measurableSet
      ((autoMeasure n F).measure_pos_of_mem_nhds hBg).ne' hN r
      (fun i k z => wave W (modulate ψ Φ (sample (r*i) k z)))
      (fun i k z => a' (sample (r*i) k z))
      (fun _ _ _ => h.measurable hW _ _)
      (mul_ne_zero (ν.measure_pos_of_mem_nhds hK0).ne' hc)
      hl' (hu Z hz N hN)] with b hb C hC
    obtain ⟨_, _, _, _, _, he⟩ := hb C hC
    exact ⟨_, he⟩
  have hr : -(r+1) < 0 := neg_neg_of_pos (by linarith [show 0 ≤ r from rate_nonneg n F hN])
  obtain ⟨x₀, h₀⟩ := eventually_atBot.1 hl
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg hr).eventually
    (eventually_le_atBot x₀)] with i hi x hx g hg
  refine (mul_le_mul_right (h₀ x (hx.2.trans hi) g hg) _).trans ?_
  simp only [wave, theta_modulate, ← coeff_last]
  exact hG.bound hW.global hK ν r hx ⟨_, hg, rfl⟩ _ (h.summable _) _ _

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Column
