module

public import OAI.NumberTheory.Langlands.Tensor.ScoreBudgetAPI.Budget
public import OAI.NumberTheory.Langlands.Tensor.ScoresAPI
import OAI.NumberTheory.Langlands.Tensor.Price.Compare
import OAI.NumberTheory.Langlands.Tensor.Sums
import OAI.NumberTheory.Langlands.Tensor.Products
import OAI.NumberTheory.Langlands.Tensor.ComparisonCompact
import OAI.NumberTheory.Langlands.WeightSum

/-!
# Scored budget bound

Apply the gap budget, cancelling the heights at measured places.
This yields an unscored price comparison with a cost at infinity
(in terms of a common Frobenius norm bound across archimedean places).
Apply it to sectors, on which the score sum of a local score is constant.
Here we take possibly different scores on the geometric and local sides,
incorporating the difference in the archimedean norm.
-/

public section
namespace OAI.NumberTheory.Langlands.Tensor

open Langlands

open MeasureTheory _root_.NumberField
set_option autoImplicit false
variable {X K : Type} [Field K] [NumberField K]
    {α : Type} [Finite α]

variable {ι : Type} [Fintype ι] {v : ι → FinPlace K}

/-- A height bound retaining designated finite places. -/
lemma height_le_exp (hv : Function.Injective v) {t : α → K} (ht : t ≠ 0)
    (hi : ∀ w : FinPlace K, ∀ a, w.toPlace.abv (t a) ≤ 1)
    {E : ℝ} (he : ∀ σ : K →+* ℂ, (∑ᶠ a, ‖σ (t a)‖ ^ 2) ≤ Real.exp (2 * E)) :
    height t ≤ (∑ i, (v i).toPlace.weight * (v i).toPlace.logF t) + E := by
  refine (height_le_arch (s := Finset.univ.map ⟨v, hv⟩)
    (fun w _ => w.logF_nonpos_iff.mpr (hi w))).trans ?_
  rw [Finset.sum_map]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ w : InfinitePlace K, w.toPlace.weight * E := by
      refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ w.toPlace.weight_pos.le
      rw [Place.logF, Real.log_le_iff_le_exp (w.toPlace.tariff.vecNorm_pos ht)]
      exact (Real.sqrt_le_sqrt (he w.embedding)).trans
        (by rw [two_mul, Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_pos _).le])
    _ = _ := by rw [← Finset.sum_mul, Place.sum_weight_infinite, one_mul]

variable [PseudoMetricSpace X] {H : Price X K}
    {L : ι → Type} [∀ i, Field (L i)]
    {f : ∀ i, K →+* L i} {τ : ∀ i, Tariff (L i)}
    {μ : ∀ i, ProbabilityMeasure (Price X (L i))}

/-- Unscored comparison from the budget. -/
lemma Price.Budget.eval_bound (hv : Function.Injective v)
    (hl : ∀ i, Price.LawCompares (μ i) H (f i) (τ i))
    (hb : H.Budget (fun i ↦ (v i).toPlace) f τ μ)
    (ha : ∀ i z, (τ i).abs (f i z) = (v i).toPlace.abv z)
    {c : ℝ} (hc : 0 < c) (hs : ∀ i, (τ i).scale = c)
    (A : Format X α) {t : α → K} (ht : t ≠ 0)
    (hi : ∀ w : FinPlace K, ∀ a, w.toPlace.abv (t a) ≤ 1)
    {E : ℝ} (he : ∀ σ : K →+* ℂ, (∑ᶠ a, ‖σ (t a)‖ ^ 2) ≤ Real.exp (2 * E)) :
    (∑ i, (v i).toPlace.weight) * (H.eval A t).unbotD 0 ≤
      (∑ i, (v i).toPlace.weight *
        ∫ p : Price X (L i), (p.eval A (f i ∘ t)).unbotD 0 ∂(μ i)) + c * E := by
  have h := (hb A t ht Finset.univ).trans (height_le_exp hv ht hi he)
  simp_rw [fun i => (hl i).integral_deficit _ (ha i) A ht, hs, ← mul_div_assoc] at h
  rw [← Finset.sum_div, div_le_iff₀ hc] at h
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    mul_left_comm _ c, ← Finset.mul_sum, ← Finset.sum_mul] at h
  linarith

variable {A : Format X α} {t : α → K}
    {κ : Type} [Finite κ]

private noncomputable def piece (A : Format X α) (t : α → K) (j : κ → α) : (κ → α) → K :=
  (A.sector j).indicator fun k => ∏ᶠ l, t (k l)

omit [PseudoMetricSpace X] [NumberField K] in
private lemma arch_piece {x y : α → ℝ} (hx : A.LocalSum x) (hy : A.LocalSum y)
    {E W c : ℝ} (σ : K →+* ℂ)
    (he : (∑ᶠ a, ‖σ (t a)‖ ^ 2 * Real.exp (2 * (y a - x a) * W / c)) ≤ Real.exp (2 * E))
    (j : κ → α) :
    (∑ᶠ k, ‖σ (piece A t j k)‖ ^ 2) ≤
      Real.exp (2 * (Nat.card κ * E - ((∑ᶠ l, y (j l)) - ∑ᶠ l, x (j l)) * W / c)) := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite κ
  let r a := 2 * (y a - x a) * W / c
  let d a := ‖σ (t a)‖ ^ 2 * Real.exp (r a)
  have hd (a) : 0 ≤ d a := by unfold d; positivity
  rw [mul_sub, Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
  simp only [finsum_eq_sum_of_fintype] at he ⊢
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ k : κ → α, ∏ l, d (k l) := by
      apply Finset.sum_le_sum
      intro k _
      by_cases hk : k ∈ A.sector j
      · have hx' := hx.sum_eq hk
        have hy' := hy.sum_eq hk
        simp only [finsum_eq_sum_of_fintype] at hx' hy'
        simp only [piece, hk, Set.indicator_of_mem, finprod_eq_prod_of_fintype, map_prod,
          norm_prod, d, r, Finset.prod_mul_distrib, ← Finset.prod_pow, ← Real.exp_sum,
          ← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
          hx', hy']
        exact le_of_eq (by ring_nf)
      · simpa [piece, hk] using Finset.prod_nonneg (s := Finset.univ) (fun l _ => hd (k l))
    _ = ∏ _ : κ, ∑ a, d a := (Fintype.prod_sum _).symm
    _ ≤ ∏ _ : κ, Real.exp (2 * E) :=
      Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => hd _) (fun _ _ => he)
    _ = _ := by rw [mul_left_comm, Nat.card_eq_fintype_card, Real.exp_nat_mul]; simp

omit [PseudoMetricSpace X] [Finite α] in
private lemma finite_piece (hi : ∀ w : FinPlace K, ∀ a, w.toPlace.abv (t a) ≤ 1)
    (j : κ → α) (w : FinPlace K) (k) : w.toPlace.abv (piece A t j k) ≤ 1 := by
  let := Fintype.ofFinite κ
  by_cases hk : k ∈ A.sector j
  · rw [piece, Set.indicator_of_mem hk, finprod_eq_prod_of_fintype, map_prod]
    exact Finset.prod_le_one₀ (fun _ _ => AbsoluteValue.nonneg ..) (fun _ _ => hi _ _)
  · simp [piece, hk]

omit [NumberField K] in
private lemma integral_piece [ScoreAPI] [Nonempty κ] {x : α → ℝ} (hx : A.LocalSum x)
    {R : Type} [Field R] {g : K →+* R} {r : Tariff R} {ν : ProbabilityMeasure (Price X R)}
    (hl : Price.LawCompares ν H g r) {u : Price X R → ℝ} (hi : Integrable u ν)
    (hu : ∀ᵐ p : Price X R ∂ν.toMeasure, p.score A (g ∘ t) x ≤ ↑(u p))
    {j : κ → α} (hn : piece A t j ≠ 0) :
    (∫ p : Price X R, (p.eval (Format.pi fun _ : κ => A) (g ∘ piece A t j)).unbotD 0 ∂ν) ≤
      Nat.card κ * (∫ p, u p ∂ν) - ∑ᶠ l, x (j l) := by
  have hne : g ∘ piece A t j ≠ 0 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hn
    exact Function.ne_iff.mpr ⟨k, (map_ne_zero _).mpr hk⟩
  have e (a : ℝ) : ∫ _, a ∂ν.toMeasure = a := by simp
  rw [le_sub_iff_add_le, ← integral_const_mul, ← e (∑ᶠ l, x (j l)),
    ← integral_add (hl.integrable_eval ..) (integrable_const _)]
  refine integral_mono_ae ((hl.integrable_eval ..).add (integrable_const _)) (hi.const_mul _) ?_
  filter_upwards [hu, hl.ae] with p hp hq
  rw [← WithBot.coe_le_coe, WithBot.coe_add, WithBot.coe_mul, WithBot.coe_natCast,
    coe_unbotD (hq.bot_iff.not.mpr hne)]
  have h := (hq.toLaw.score.sector_id _ hx _).mp hp j
  rwa [Price.ind_finprod_comp] at h

private lemma combine [Nonempty ι] {w a b : ι → ℝ} (hw : ∀ i, 0 < w i) {W}
    (hs : ∑ i, w i = W) {n c x y E p : ℝ} (hc : 0 < c)
    (h : W * p ≤ (∑ i, w i * a i) + c * (n * E - (y-x) * W / c))
    (h' : ∀ i, a i ≤ n * b i - x) :
    p + y ≤ n * (((∑ i, w i * b i) + c * E) / W) := by
  have hW : 0 < W := hs ▸ Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  rw [← mul_div_assoc, le_div_iff₀ hW]
  have he : (∑ i, w i * a i) ≤ ∑ i, w i * (n * b i - x) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h' i) (hw i).le
  simp only [mul_sub, mul_left_comm _ n, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hs] at he
  rw [mul_sub, mul_div_cancel₀ _ hc.ne'] at h
  linarith

/-- Gap budget bound on scored prices, assuming the sector API. -/
theorem scoreBudgetOfScore [ScoreAPI] : ScoreBudgetAPI := by
  constructor
  intro X K _ _ _ H hH ι _ _ v hv L _ f τ μ hl hb ha c hc hs W α _ A t x y hx hy hi E he u hu he'
  refine (hH.toLaw.score.sector_id _ hy _).mpr ?_
  intro κ _ _ j
  let B := Format.pi fun _ : κ => A
  change H.eval B (piece A t j) + _ ≤ _
  by_cases hn : piece A t j = 0
  · rw [hH.bot_iff.mpr hn, WithBot.bot_add]
    exact bot_le
  rw [← coe_unbotD (hH.bot_iff.not.mpr hn) 0, ← WithBot.coe_add,
    ← WithBot.coe_natCast, ← WithBot.coe_mul, WithBot.coe_le_coe]
  exact combine (fun i => (v i).toPlace.weight_pos) rfl hc
    (hb.eval_bound hv hl ha hc hs B hn (finite_piece hi j)
      (fun σ => arch_piece hx hy σ (he σ) j))
    (fun i => integral_piece hx (hl i) (hu i) (he' i) hn)

end OAI.NumberTheory.Langlands.Tensor
