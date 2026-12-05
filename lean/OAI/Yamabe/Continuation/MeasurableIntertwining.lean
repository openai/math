module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

namespace OAI

/-!
# Intertwining in measure

A distance by matching data on a measure space, up to action by a compact group and
a small exceptional set. At distance zero a single match works almost everywhere.
-/

@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal
namespace Yamabe.Continuation.PerturbedEquations.Observations

/-- A pointwise approximate matching criterion for data terms `A`, with sample space
`S` and matching group `G`. -/
structure MatchingRule (A S G : Type) [Group G] where
  fit : A → A → G → ℝ → S → Prop
  mono : ∀ {a b g p e e'}, fit a b g e p → e ≤ e' → fit a b g e' p
  refl : ∀ a p, fit a a 1 0 p
  symm : ∀ {a b g e p}, fit a b g e p → fit b a g⁻¹ e p
  trans : ∀ {a b c g h e e' p},
    fit a b g e p → fit b c h e' p → fit a c (h * g) (e + e') p

namespace MatchingRule

variable {A S G : Type} [Group G] (r : MatchingRule A S G) [MeasurableSpace S]
  (μ : Measure S)

/-- Match at cost e: tolerance e, exceptional set of outer measure ≤ e. -/
def ApproximateMatch (a b : A) (e : ℝ) : Prop :=
  ∃ g, μ.real {p | ¬ r.fit a b g e p} ≤ e

/-- Matching cost. -/
def matchingDistance (a b : A) : ℝ :=
  sInf {e | r.ApproximateMatch μ a b e}

variable [IsFiniteMeasure μ] {r μ} {a b c : A} {e e' : ℝ}

theorem near_of_subset {s : Set S} (g : G)
    (he : μ.real s ≤ e)
    (h : ∀ p, p ∉ s → r.fit a b g e p) : r.ApproximateMatch μ a b e :=
  ⟨g, le_trans (measureReal_mono (fun p hn => Classical.byContradiction fun hp => hn (h p hp))
      (measure_ne_top μ s)) he⟩

theorem near_nonempty (r : MatchingRule A S G) (μ : Measure S) [IsFiniteMeasure μ] (a b : A) :
    {e | r.ApproximateMatch μ a b e}.Nonempty :=
  ⟨μ.real univ, near_of_subset 1 le_rfl fun _ hp => (hp trivial).elim⟩

omit [IsFiniteMeasure μ] in
theorem ApproximateMatch.nonneg (h : r.ApproximateMatch μ a b e) : 0 ≤ e := by
  obtain ⟨_, h⟩ := h
  exact measureReal_nonneg.trans h

theorem ApproximateMatch.mono (h : r.ApproximateMatch μ a b e) (he : e ≤ e') :
    r.ApproximateMatch μ a b e' := by
  obtain ⟨g, h⟩ := h
  exact near_of_subset g (h.trans he) fun _ hp => r.mono (Classical.byContradiction hp) he

theorem ApproximateMatch.symm (h : r.ApproximateMatch μ a b e) : r.ApproximateMatch μ b a e := by
  obtain ⟨g, h⟩ := h
  exact near_of_subset g⁻¹ h fun _ hp => r.symm (Classical.byContradiction hp)

theorem ApproximateMatch.trans (h : r.ApproximateMatch μ a b e) (k : r.ApproximateMatch μ b c e') :
    r.ApproximateMatch μ a c (e + e') := by
  obtain ⟨g, h⟩ := h
  obtain ⟨g', k⟩ := k
  refine near_of_subset (g' * g) ((measureReal_union_le _ _).trans (add_le_add h k)) ?_
  intro p hp
  exact r.trans (b := b) (Classical.byContradiction fun h => hp (.inl h))
    (Classical.byContradiction fun h => hp (.inr h))

omit [IsFiniteMeasure μ] in
theorem ApproximateMatch.matchingDistance_le (h : r.ApproximateMatch μ a b e) :
    r.matchingDistance μ a b ≤ e :=
  csInf_le ⟨0, fun _ h => ApproximateMatch.nonneg h⟩ h

theorem near_of_matchingDistance_lt (h : r.matchingDistance μ a b < e) :
    r.ApproximateMatch μ a b e := by
  obtain ⟨_, he, he'⟩ := exists_lt_of_csInf_lt (r.near_nonempty μ a b) h
  exact ApproximateMatch.mono he he'.le

theorem le_matchingDistance (h : ∀ e', r.ApproximateMatch μ a b e' → e ≤ e') :
    e ≤ r.matchingDistance μ a b :=
  le_csInf (r.near_nonempty μ a b) h

theorem matchingDistance_nonneg : 0 ≤ r.matchingDistance μ a b :=
  le_matchingDistance fun _ h => h.nonneg

theorem matchingDistance_zero_of_intertwinesWithin (μ : Measure S) [IsFiniteMeasure μ] {g : G}
    (h : ∀ p, r.fit a b g 0 p) : r.matchingDistance μ a b = 0 :=
  le_antisymm (near_of_subset g (measureReal_empty (μ := μ)).le (fun p _ => h p)).matchingDistance_le
    matchingDistance_nonneg

variable (r μ) in
theorem matchingDistance_self (a : A) : r.matchingDistance μ a a = 0 :=
  matchingDistance_zero_of_intertwinesWithin μ (r.refl a)

variable (r μ) in
theorem matchingDistance_symm (a b : A) : r.matchingDistance μ a b = r.matchingDistance μ b a :=
  le_antisymm (le_matchingDistance fun _ h => h.symm.matchingDistance_le)
    (le_matchingDistance fun _ h => h.symm.matchingDistance_le)

variable (r μ) in
theorem matchingDistance_triangle (a b c : A) :
    r.matchingDistance μ a c ≤ r.matchingDistance μ a b + r.matchingDistance μ b c := by
  refine sub_le_iff_le_add.mp <| le_matchingDistance fun _ h => sub_le_iff_le_add.mpr ?_
  exact sub_le_iff_le_add'.mp <| le_matchingDistance fun _ k =>
    sub_le_iff_le_add'.mpr (h.trans k).matchingDistance_le

variable (r μ) in
theorem dist_matchingDistance (a b c : A) :
    dist (r.matchingDistance μ a c) (r.matchingDistance μ b c) ≤ r.matchingDistance μ a b :=
  abs_sub_le_iff.mpr ⟨sub_le_iff_le_add.mpr (r.matchingDistance_triangle μ a b c),
    r.matchingDistance_symm μ b a ▸ sub_le_iff_le_add.mpr (r.matchingDistance_triangle μ b a c)⟩

theorem matchingDistance_congr (h : r.matchingDistance μ a b = 0) (c : A) :
    r.matchingDistance μ a c = r.matchingDistance μ b c :=
  dist_eq_zero.mp <| le_antisymm ((r.dist_matchingDistance _ a b c).trans h.le) dist_nonneg

theorem tendsto_matchingDistance {I : Type} {l : Filter I} {u : I → A}
    (h : ∀ e > 0, ∀ᶠ i in l, r.ApproximateMatch μ (u i) a e) (c : A) :
    Tendsto (fun i => r.matchingDistance μ (u i) c) l (𝓝 (r.matchingDistance μ a c)) :=
  Metric.tendsto_nhds.mpr fun _ he =>
    (h _ (half_pos he)).mono fun i hi =>
      ((r.dist_matchingDistance _ (u i) a c).trans hi.matchingDistance_le).trans_lt (half_lt_self he)

/-- Cost zero gives one match working almost everywhere. -/
theorem ae_intertwinesWithin_of_zero [TopologicalSpace G] [CompactSpace G]
    (hc : ∀ p, IsClosed { q : G × ℝ | r.fit a b q.1 q.2 p })
    (h : r.matchingDistance μ a b = 0) :
    ∃ g, ∀ᵐ p ∂μ, r.fit a b g 0 p := by
  obtain ⟨e, hpos, hfin⟩ := ENNReal.exists_pos_sum_of_countable ENNReal.top_ne_zero ℕ
  have he : Tendsto (fun n => (e n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.coe_toReal, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hfin.ne)
  have hn (n : ℕ) : r.ApproximateMatch μ a b (e n) :=
    near_of_matchingDistance_lt (h.trans_lt (NNReal.coe_pos.mpr (hpos n)))
  unfold ApproximateMatch at hn
  choose g hg using hn
  let bad n := {p | ¬ r.fit a b (g n) (e n) p}
  have hbad (n : ℕ) : μ (bad n) ≤ (e n : ℝ≥0∞) :=
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.coe_ne_top).mp (by
      rw [ENNReal.coe_toReal]
      exact hg n)
  have hae := ae_eventually_notMem ((ENNReal.tsum_le_tsum hbad).trans_lt hfin).ne
  let l := Ultrafilter.of (atTop : Filter ℕ)
  let k := (l.map g).lim
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hk : Tendsto g l (𝓝 k) := (l.map g).le_nhds_lim
  refine ⟨k, hae.mono fun p hp => ?_⟩
  exact (hc p).mem_of_tendsto (hk.prodMk_nhds (he.mono_left hl))
    (hl (hp.mono fun _ hn => Classical.byContradiction hn))

end MatchingRule

open TopologicalSpace

/-- Pick countably many pivots so distances to them detect all points at which one argument
lies in one of countably many separable families, assuming continuity on each family. -/
theorem MatchingRule.exists_pivots {A S G : Type} [Group G] (r : MatchingRule A S G)
    [MeasurableSpace S]
    (μ : Measure S) [IsFiniteMeasure μ]
    {B : Type} [Countable B] {Y : B → Type}
    [∀ b, TopologicalSpace (Y b)] [∀ b, SeparableSpace (Y b)] [∀ b, Nonempty (Y b)]
    (j : ∀ b, Y b → A)
    (h : ∀ b z, Continuous (fun x => r.matchingDistance μ (j b x) z))
    (fallback : A) :
    ∃ piv : ℕ → A, ∀ b x z, (∀ n, r.matchingDistance μ (j b x) (piv n) = r.matchingDistance μ z (piv n)) →
      r.matchingDistance μ (j b x) z = 0 := by
  obtain ⟨s, hs⟩ := exists_surjective_nat (Option (B × ℕ))
  let place (p : B × ℕ) := j p.1 (denseSeq _ p.2)
  refine ⟨fun n => (s n).elim fallback place, fun b x z he => ?_⟩
  have heq := (denseRange_denseSeq (Y b)).equalizer (h b (j b x)) (h b z) (by
    funext k
    change r.matchingDistance μ _ (j b x) = r.matchingDistance μ _ z
    rw [r.matchingDistance_symm μ _ (j b x), r.matchingDistance_symm μ _ z]
    obtain ⟨n, hn⟩ := hs (some (b, k))
    simpa only [hn, Option.elim, place] using he n)
  exact (congrFun heq x).symm.trans (r.matchingDistance_self μ _)

section Glue

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}
  [μ.IsOpenPosMeasure]

theorem frequently_of_ae (x : X) {p : X → Prop} (h : ∀ᵐ y ∂μ, p y) :
    ∃ᶠ y in 𝓝 x, p y :=
  mem_closure_iff_frequently.mp (Measure.dense_of_ae h x)

/-- Glue regular versions. -/
theorem glue_ae [CompactSpace X] {V : Type} [MetricSpace V] (Reg : (X → V) → X → Prop)
    (hcongr : ∀ {f g x}, Reg f x → f =ᶠ[𝓝 x] g → Reg g x)
    (hdist : ∀ {f g x}, Reg f x → Reg g x → ContinuousAt (fun y => dist (f y) (g y)) x)
    {u : X → V}
    (hloc : ∀ x, ∃ s, IsOpen s ∧ x ∈ s ∧ ∃ v,
      (∀ y ∈ s, Reg v y) ∧ ∀ᵐ y ∂μ, y ∈ s → v y = u y) :
    ∃ v, (∀ x, Reg v x) ∧ v =ᵐ[μ] u := by
  choose s ho hs f hr he using hloc
  let v := fun y => f y y
  have hcon (x) : f x =ᶠ[𝓝 x] v := by
    filter_upwards [(ho x).mem_nhds (hs x)] with y hy
    have hc := hdist (hr x y hy) (hr y y (hs y))
    apply dist_eq_zero.mp
    refine tendsto_nhds_unique_of_frequently_eq hc tendsto_const_nhds ?_
    refine ((frequently_of_ae y ((he x).and (he y))).and_eventually
      (inter_mem ((ho x).mem_nhds hy) ((ho y).mem_nhds (hs y)))).mono ?_
    rintro z ⟨⟨hx, hy⟩, hx', hy'⟩
    exact dist_eq_zero.mpr ((hx hx').trans (hy hy').symm)
  refine ⟨v, fun x => hcongr (hr x x (hs x)) (hcon x), ?_⟩
  have hub (x) : v =ᶠ[𝓝 x ⊓ ae μ] u := by
    filter_upwards [mem_inf_of_left (hcon x), mem_inf_of_left ((ho x).mem_nhds (hs x)),
      mem_inf_of_right (he x)] with y hy hy' hy''
    exact hy.symm.trans (hy'' hy')
  rw [← top_inf_eq (ae μ), ← nhdsSet_univ]
  exact isCompact_univ.mem_nhdsSet_inf_of_forall (fun x _ => hub x)

end Glue

end Yamabe.Continuation.PerturbedEquations.Observations

end

end

end OAI
