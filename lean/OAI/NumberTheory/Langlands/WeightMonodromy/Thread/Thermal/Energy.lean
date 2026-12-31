module

public import OAI.NumberTheory.Langlands.Tile
public import OAI.NumberTheory.Langlands.Bose.BetaAPI
import OAI.NumberTheory.Langlands.Bose.Bridge
import OAI.NumberTheory.Langlands.Bose.Placements

/-!
# Exact sensor seam energy

When the two sensors use the same fresh readings, fresh window prices
reduce their joint price to a bulk integral. This file takes the two
limits and obtains the energy formula.

We allow the readings to depend on the index. This will be useful in
justifying uniformity for Jensen inequalities.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal

open Bose Tensor Filter Topology _root_.MeasureTheory

variable {K ι : Type} [Field K] [Fintype ι] {T : Thermal K}

/-- Use a varying presentation. -/
@[expose] def Raw.diag {A} (x : Index → T.Raw A) : T.Raw A where
  dn i := (x i).dn i
  up i := (x i).up i

/-- Sensor with readings chosen at each index. -/
@[expose] def varies (T : Thermal K) (L : Lab finiteKit) (B : Body) (f : ι → ℂ → ℝ)
    (y : Index → T.Tag → ι → L → K) : T.Raw (register (replica L)) :=
  .diag (fun i => (T.sensor L B f (y i)).raw)

variable (L : Lab finiteKit) (B C : Body) {f g : ι → ℂ → ℝ}

lemma varies_anchor (f : ι → ℂ → ℝ) (y : Index → T.Tag → ι → L → K) :
    (T.varies L B f y).Anchored := by
  classical
  let s := B.base ∪ Finset.univ.biUnion (fun j => windowSites B (fun z => B z + f j z))
  refine ⟨s, .of_forall fun i t => and_self_iff.mpr ?_⟩
  change ((tile L i.n ((T.sensor L B f (y i)).draw i.b t)).shift _).support ⊆ s
  rw [Sheet.support_shift]
  apply support_tile
  unfold sensor
  apply Sheet.support_mul
  · exact (support_labels ..).trans Finset.subset_union_left
  · refine Sheet.support_prod _ _ (fun j hj => ?_)
    intro z hz
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨j,hj,support_window _ _ _ _ hz⟩)

lemma sensor_anchor (f : ι → ℂ → ℝ) (y : T.Tag → ι → L → K) :
    (T.sensor L B f y).raw.Anchored :=
  varies_anchor L B f (fun _ => y)

/-- Sensor energy formula. -/
@[expose] def energy (f g : ι → ℂ → ℝ) : ℝ :=
  logCard L * B.energy C + ∑ j, excessEnergy B C (f j) (g j)

lemma energy_self (f : ι → ℂ → ℝ) : energy L B B f f = 0 := by simp [energy]

lemma varies_zero (y : Index → T.Tag → ι → L → K) :
    T.varies L 0 (fun _ => 0) y = 0 := by
  simp only [varies, sensor_zero, body_raw, zero_polygon]
  rfl

private def bulk (f g : ι → ℂ → ℝ) (t : ℝ) (μ : Measure Space) : ℝ :=
  logCard L * (t * (meanWidth (B.bridge C t) - t - (B.width + C.width)/2)) +
  ∑ j, t * ((∫ v, upgrade B C (f j) (g j) t v ∂μ) - (amount (f j) + amount (g j))/2)

variable {q : ℕ}

private lemma bulk_eq (f g : ι → ℂ → ℝ) (t : ℝ) (μ : Measure Space) :
    bulk L B C f g t μ =
      t * ((meanWidth (B.bridge C t) * logCard L +
        ∑ j, ∫ v, upgrade B C (f j) (g j) t v ∂μ) -
        ((B.width * logCard L + ∑ j, amount (f j))/2 +
        (C.width * logCard L + ∑ j, amount (g j))/2 + t * logCard L)) := by
  rw [bulk, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div,
    Finset.sum_add_distrib]
  ring

private lemma bulk_limit [BetaAPI]
    (h : ∀ j, ∃ a, Band a (q*a) (f j) ∧ Band a (q*a) (g j)) {J} (hJ : 0 < J) :
    Tendsto (fun i : Index => bulk L B C f g (i.s*J) (beta i.b))
      omega.f (𝓝 (energy L B C f g / 2)) := by
  have lim : Tendsto (fun t => bulk L B C f g t liquid3)
      atTop (𝓝 (energy L B C f g / 2)) := by
    rw [energy, add_div, Finset.sum_div, mul_div_assoc]
    refine ((width_limit B C).const_mul _).add (tendsto_finsetSum _ fun j _ => ?_)
    obtain ⟨_,hf,hg⟩ := h j
    exact upgrade_limit B C hf hg
  apply tendsto_of_iterated (f := fun n b => bulk L B C f g (zoom n*J) (beta b))
    (lim.comp (tendsto_zoom.atTop_mul_const hJ))
  refine .of_forall fun n => ?_
  dsimp only [Function.comp_apply, bulk]
  refine tendsto_const_nhds.add (tendsto_finsetSum _ fun j _ => ?_)
  obtain ⟨_,hf,hg⟩ := h j
  exact tendsto_const_nhds.mul ((BetaAPI.tendsto
    (integrable_upgrade B C hf hg (mul_pos (zoom_pos n) hJ))).sub_const _)

private lemma bill_sensor [FreshWindowAPI] {y : T.Tag → ι → L → K}
    (hy : T.Fresh q y)
    (h : ∀ j, ∃ a, Band a (q*a) (f j) ∧ Band a (q*a) (g j)) (J i w) :
    (T.sensor L B f y).bill (T.sensor L C g y) J i w =
      ↑(meanWidth (B.bridge C (i.s*J)) * logCard L +
        ∑ j, ∫ v, upgrade B C (f j) (g j) (i.s*J) v ∂(beta i.b)) := by
  let := Fintype.ofFinite (L : Type)
  simp only [Panel.bill, sensor, finsum_eq_sum_of_fintype]
  apply FreshWindowAPI.join (T.law i w) (T.side i w) i.b_pos (hy i w)
    (f := fun j z => B z + f j z) (g := fun j z => C z + g j z)
  intro j
  obtain ⟨a,hf,hg⟩ := h j
  exact ⟨a,hf.inBand B,hg.inBand C⟩

private lemma price_diag {A} (x y : Index → T.Raw A) J i w :
    T.price (.diag x) (.diag y) J i w = T.price (x i) (y i) J i w := rfl

variable [SheetAPI] [FreshWindowAPI] [BetaAPI]

theorem varies_prices {y : Index → T.Tag → ι → L → K}
    (hy : ∀ i, T.Fresh q (y i))
    (h : ∀ j, ∃ a, Band a (q*a) (f j) ∧ Band a (q*a) (g j)) {J} (hJ : 0 < J) :
    T.Prices (T.varies L B f y) (T.varies L C g y) J (energy L B C f g / (2*J)) := by
  rw [Prices, div_mul_eq_div_div]
  have lim := bulk_limit L B C h hJ
  refine ((EReal.tendsto_coe.mpr (lim.div_const J)).comp T.tendsto_trial).congr ?_
  rintro ⟨i,w⟩
  change ↑(bulk L B C f g (i.s * J) (beta i.b) / J) =
    T.price (T.varies L B f y) (T.varies L C g y) J i w
  rw [varies, varies, price_diag]
  rw [price_tile, Panel.net, bill_sensor L B C (hy i) h, ← EReal.coe_sub, ← EReal.coe_mul,
    bulk_eq, mul_comm i.s J, mul_assoc, mul_div_cancel_left₀ _ hJ.ne']
  rfl

variable {y : Index → T.Tag → ι → L → K}
  (hy : ∀ i, T.Fresh q (y i)) (hf : ∀ j, ∃ a, Band a (q*a) (f j))
include hy hf

lemma varies_self {J} (hJ : 0 < J) :
    T.Prices (T.varies L B f y) (T.varies L B f y) J 0 := by
  rw [← zero_div (2*J), ← energy_self L B f]
  exact varies_prices L B B hy (by simpa) hJ

lemma varies_blank {J} (hJ : 0 < J) :
    T.Prices (T.varies L B f y) 0 J (energy L B 0 f 0 / (2*J)) := by
  rw [← varies_zero L y]
  refine varies_prices L B 0 hy ?_ hJ
  intro j
  obtain ⟨_,h⟩ := hf j
  exact ⟨_,h,Band.zero h.pos _⟩

lemma varies_good : (T.varies L B f y).Good := by
  refine Raw.good_of_prices (varies_anchor L B f y).supported
    (fun _ => varies_self L B hy hf)
    (fun _ hJ => ⟨_,varies_blank L B hy hf hJ⟩) ?_
  rw [← varies_zero L y]
  intro J hJ
  refine ⟨_,varies_prices L 0 B hy ?_ hJ⟩
  intro j
  obtain ⟨_,h⟩ := hf j
  exact ⟨_,Band.zero h.pos _,h⟩

variable [ThreadAPI] (M : Model T)

lemma varies_rank : rk (M.pt (T.varies L B f y)) = 0 := by
  simpa using (M.energy (varies_good L B hy hf) Raw.good_zero
    (fun _ => varies_blank L B hy hf)).1

lemma varies_centered : M.sys.Centered (M.pt (T.varies L B f y)) :=
  M.energy_centered (varies_good L B hy hf) (fun _ => varies_blank L B hy hf)

omit hf

lemma varies_metric
    (h : ∀ j, ∃ a, Band a (q*a) (f j) ∧ Band a (q*a) (g j)) :
    dist (M.pt (T.varies L B f y)) (M.pt (T.varies L C g y)) ^ 2 =
      energy L B C f g := by
  choose a hf hg using h
  exact (M.energy (varies_good L B hy (fun j => ⟨_,hf j⟩))
    (varies_good L C hy (fun j => ⟨_,hg j⟩))
    (fun _ => varies_prices L B C hy (fun j => ⟨_,hf j,hg j⟩))).2

omit hy

lemma sensor_valid {z : T.Tag → ι → L → K}
    (hz : T.Fresh q z) (hf : ∀ j, ∃ a, Band a (q*a) (f j)) :
    (T.sensor L B f z).Valid M :=
  ⟨varies_good L B (fun _ => hz) hf,
    varies_rank L B (fun _ => hz) hf M,
    varies_centered L B (fun _ => hz) hf M⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal

/-! ### Rectangular cost, also used for Jensen -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Real _root_.MeasureTheory Filter Topology

variable {K : Type} [Field K] {T : Thermal K} [ThreadAPI]

namespace Thermal

@[expose] def rect (T : Thermal K) {A} (x y : T.Raw A) (J : ℝ)
    (i : Index) (w : T.Sample i) : ℝ :=
  exp ((T.price x y J i w).toReal / J)

/-- On a tail the prices are finite and rectangular costs integrable. -/
lemma rectangle {A} {x y : T.Raw A} (hx : x.Good) (hy : y.Good)
    {J} (hJ : 0 < J) :
    ∀ᶠ i in omega.f, Integrable (T.rect x y J i) (T.μ i) ∧
      ∀ w, ↑(T.price x y J i w).toReal = T.price x y J i w := by
  obtain ⟨C,h⟩ := T.rawLaw.price_bounded hx hy hJ
  filter_upwards [h] with i hi
  have eq (w) : ↑(T.price x y J i w).toReal = T.price x y J i w :=
    EReal.coe_toReal ((hi w).2.trans_lt (EReal.coe_lt_top _)).ne
      ((EReal.bot_lt_coe _).trans_le (hi w).1).ne'
  refine ⟨(integrable_const (exp (C/J))).mono' ?_ (.of_forall fun w => ?_),eq⟩
  · exact (((T.rawLaw.measurable_price _ _ _ _).ereal_toReal.div_const _).exp).aestronglyMeasurable
  · rw [rect, Real.norm_of_nonneg (exp_pos _).le, exp_le_exp]
    exact div_le_div_of_nonneg_right (EReal.coe_le_coe_iff.mp
      ((eq w).le.trans (hi w).2)) hJ.le

end Thermal

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
