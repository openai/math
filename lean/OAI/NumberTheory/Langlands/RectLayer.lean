module

public import OAI.NumberTheory.Langlands.ScoreLaw
public import OAI.MeasureTheory.Langlands.AddsTo
import OAI.NumberTheory.Langlands.Score.PairLayer
import OAI.NumberTheory.Langlands.Lovasz

/-!
# Pairing by centered layers

For flags in symmetric bounded ranges: integrating the cuts as indicators
minus 1/2 over that range. In particular the pairing is the double integral
on that rectangle of a simple linear combination of four ranks.
-/

public section
noncomputable section

open MeasureTheory

namespace OAI.NumberTheory.Langlands.Score

open MeasureTheory.Langlands

variable {L : Type*} [CompleteLattice L] [Ranked L]

section

variable (F G : Score L)

theorem ge_stronglyMeasurable [MetricSpace L] [RankMetric L] :
    StronglyMeasurable F.ge := by
  have h : ContinuousOn F.ge {t | ContinuousAt F.ge t} :=
    fun _ ht => ContinuousAt.continuousWithinAt ht
  exact h.stronglyMeasurable_of_countable_compl (rank_countable_discont F.ge_antitone)

/-- Centered rectangular kernel (rank or other evaluation `r`). -/
@[expose] def rectLayer (r : L → ℝ) (z : ℝ × ℝ) : ℝ :=
  r (F.ge z.1 ⊓ G.ge z.2) - r (F.ge z.1)/2 - r (G.ge z.2)/2 + r ⊤/4

section
omit [Ranked L]

theorem rectLayer_sub (r s : L → ℝ) (z : ℝ × ℝ) :
    F.rectLayer G (fun x => r x - s x) z = F.rectLayer G r z - F.rectLayer G s z := by
  unfold rectLayer; ring

theorem rectLayer_mul (c : ℝ) (r : L → ℝ) (z : ℝ × ℝ) :
    F.rectLayer G (fun x => c * r x) z = c * F.rectLayer G r z := by
  unfold rectLayer; ring

theorem rectLayer_finsetSum {ι : Type*} (s : Finset ι) (r : ι → L → ℝ) (z : ℝ × ℝ) :
    F.rectLayer G (fun x => ∑ i ∈ s, r i x) z = ∑ i ∈ s, F.rectLayer G (r i) z := by
  simp [rectLayer, Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]

theorem abs_rectLayer {r : L → ℝ} {b : ℝ} (h : ∀ x, |r x| ≤ b) (z : ℝ × ℝ) :
    |F.rectLayer G r z| ≤ 9/4*b := by
  unfold rectLayer
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (h (F.ge z.1)), abs_le.mp (h (G.ge z.2)),
    abs_le.mp (h ⊤), abs_le.mp (h (F.ge z.1 ⊓ G.ge z.2))]

theorem rectLayer_bounds {r : L → ℝ} (hm : Monotone r) (h : 0 ≤ r ⊥) (z : ℝ × ℝ) :
    -(3/4*r ⊤) ≤ F.rectLayer G r z ∧ F.rectLayer G r z ≤ r ⊤ / 4 := by
  unfold rectLayer
  generalize F.ge z.1 = x
  generalize G.ge z.2 = y
  constructor
  · linarith [hm (show x ≤ ⊤ from le_top), hm (show y ≤ ⊤ from le_top),
      hm (show ⊥ ≤ x ⊓ y from bot_le)]
  · linarith [hm (show x ⊓ y ≤ x from inf_le_left),
      hm (show x ⊓ y ≤ y from inf_le_right)]

end

theorem abs_rectLayer_rk [CutOK L] (z : ℝ × ℝ) :
    |F.rectLayer G rk z| ≤ rk (⊤ : L) / 4 := by
  refine abs_le.mpr ⟨?_, (F.rectLayer_bounds G rk_mono (rk_nonneg _) z).2⟩
  unfold rectLayer
  generalize F.ge z.1 = x
  generalize G.ge z.2 = y
  linarith [rk_sup_add_rk_inf x y, rk_nonneg (x ⊓ y), rk_mono (show x ⊔ y ≤ ⊤ from le_top)]

theorem measurable_rectLayer [MetricSpace L] [RankMetric L]
    {r : L → ℝ} (hc : Continuous r) : Measurable (F.rectLayer G r) := by
  have hx : StronglyMeasurable (fun z : ℝ × ℝ => F.ge z.1) :=
    F.ge_stronglyMeasurable.comp_measurable measurable_fst
  have hy : StronglyMeasurable (fun z : ℝ × ℝ => G.ge z.2) :=
    G.ge_stronglyMeasurable.comp_measurable measurable_snd
  have hxy := hc.comp lipschitz_rk_inf.continuous
  exact (((hxy.comp_stronglyMeasurable (hx.prodMk hy)).measurable.sub
    ((hc.comp_stronglyMeasurable hx).measurable.div_const _)).sub
    ((hc.comp_stronglyMeasurable hy).measurable.div_const _)).add measurable_const

theorem integrable_rectLayer [MetricSpace L] [RankMetric L]
    (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] {r : L → ℝ} {b : ℝ}
    (hc : Continuous r) (h : ∀ x, |r x| ≤ b) :
    Integrable (F.rectLayer G r) μ :=
  (integrable_const (9/4*b)).mono' (F.measurable_rectLayer G hc).aestronglyMeasurable
    (ae_of_all _ (F.abs_rectLayer G h))

end

variable {F G : Score L} {M N : ℝ}

omit [Ranked L] in
private theorem full (h : F.InRange (-M) M) {t : ℝ} (ht : t ≤ -M) : F.ge t = ⊤ :=
  top_unique (by simpa [ht] using h.1 t)

omit [Ranked L] in
private theorem empty (h : F.InRange (-M) M) {t : ℝ} (ht : M < t) : F.ge t = ⊥ :=
  bot_unique (by simpa [ht.not_ge] using h.2 t)

variable [CutOK L]

theorem addsTo_pair_ind (hm : 0 ≤ M) (h : F.InRange (-M) M) (y : L) :
    AddsTo (bandVol M) (fun t => rk (F.ge t ⊓ y) - rk y/2) (F.pair (.ind y)) := by
  obtain ⟨hi,he⟩ := pair_ind_by_layer
    (show F.Bounded from ⟨_,_,h⟩).l2.l1 y
  simp_rw [inf_comm _ y]
  exact AddsTo.center hm ⟨hi, he.symm⟩
    (fun t ht => by rw [full h ht, inf_top_eq])
    (fun t ht => by rw [empty h ht, inf_bot_eq, rk_bot])

theorem addsTo_mean (hm : 0 ≤ M) (h : F.InRange (-M) M) :
    AddsTo (bandVol M) (fun t => rk (F.ge t) - rk (⊤ : L)/2) F.mean := by
  simpa using addsTo_pair_ind hm h ⊤

theorem addsTo_pair (hn : 0 ≤ N) (hf : F.L1) (hg : G.InRange (-N) N) :
    AddsTo (bandVol N) (fun t => F.pair (.ind (G.ge t)) - F.mean/2) (F.pair G) := by
  obtain ⟨hi,he⟩ := hf.pair_by_layer (show G.Bounded from ⟨_,_,hg⟩)
  exact AddsTo.center hn ⟨hi, he.symm⟩
    (fun t ht => by simp [full hg ht])
    (fun t ht => by simp [empty hg ht])

theorem addsTo_rectLayer (hm : 0 ≤ M) (hn : 0 ≤ N)
    (hf : F.InRange (-M) M) (hg : G.InRange (-N) N) :
    AddsTo ((bandVol M).prod (bandVol N)) (F.rectLayer G rk) (F.pair G) := by
  let := Ranked.metricSpace L
  refine AddsTo.prod ?_ ?_ (addsTo_pair hn (show F.Bounded from ⟨_,_,hf⟩).l2.l1 hg)
  · exact F.integrable_rectLayer G _ continuous_rk (b := rk (⊤ : L))
      (fun x => by rw [abs_of_nonneg (rk_nonneg x)]; exact rk_mono le_top)
  · intro t
    refine ((addsTo_pair_ind hm hf (G.ge t)).sub
      ((addsTo_mean hm hf).div_const 2)).congr ?_
    intro s
    unfold rectLayer
    ring

theorem _root_.OAI.NumberTheory.Langlands.addsTo_bandVol_prod_const (hm : 0 ≤ M) (hn : 0 ≤ N) (c : ℝ) :
    AddsTo ((bandVol M).prod (bandVol N)) (fun _ => c) (2*M*(2*N)*c) := by
  convert AddsTo.const ((bandVol M).prod (bandVol N)) c using 1
  rw [← bandVol_mass hm, ← bandVol_mass hn]
  unfold Measure.real
  rw [← Set.univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul]

theorem abs_pair_band (hm : 0 ≤ M) (hn : 0 ≤ N)
    (hf : F.InRange (-M) M) (hg : G.InRange (-N) N) :
    |F.pair G| ≤ M*N*rk (⊤ : L) := by
  refine ((addsTo_rectLayer hm hn hf hg).abs_le
    (addsTo_bandVol_prod_const hm hn _) (F.abs_rectLayer_rk G)).trans ?_
  exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.Score
