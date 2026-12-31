module

public import OAI.NumberTheory.Langlands.ScoreLimit
public import OAI.NumberTheory.Langlands.Degree.LovaszDefs
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Topology.Instances.EReal.Lemmas
import OAI.NumberTheory.Langlands.ScoreWeak
import OAI.MeasureTheory.Langlands.FatouLocal
import OAI.NumberTheory.Langlands.Lovasz

/-!
# Upper bound for Lovász extension in limits

Assume upper relaxation for degrees plus convergence of the total degrees.
Use the degrees in limit units (i.e. rescale beforehand if necessary).

Instead of sampling costs on a partition (P1 `amb:flaglimits`), note the relaxation bound
gives **local** eventual control in the level parameter, at continuity levels other
than zero. Indeed all images of levels varying in a small interval are sandwiched between
nearby levels. This local control gives a reverse Fatou lemma by reduction to a countably
generated filter.
-/

public section

open Filter MeasureTheory Set Topology

namespace OAI.NumberTheory.Langlands.RankLimit.HasScore

open MeasureTheory.Langlands

variable {I : Type*} {U : UFrame I} {L : I → Type*} {c : I → ℝ} {M : Type*}
  [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
  [CompleteLattice M] [Ranked M] [CutOK M]
  {R : RankLimit U L c M}
  {f : ∀ i, Score (L i)} {F : Score M}
  {d : ∀ i, Degree (L i)} {D : Degree M}

private lemma interval (hf : R.HasScore f F) {t} (ht : F.gt t = F.ge t)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ s ∈ 𝓝 t, ∀ y : I → ℝ, (∀ᶠ i in U.f, y i ∈ s) →
      rdist (R (fun i => (f i).ge (y i))) (F.ge t) < δ := by
  let := Ranked.metricSpace M
  have hl := F.tendsto_ge_left t
  have hr := F.tendsto_gt_right t
  rw [ht] at hr
  obtain ⟨a,ha,hda⟩ := (eventually_mem_nhdsWithin.and
    (Metric.tendsto_nhds.mp hl _ (half_pos hδ))).exists
  obtain ⟨b,hb,hdb⟩ := (eventually_mem_nhdsWithin.and
    (Metric.tendsto_nhds.mp hr _ (half_pos hδ))).exists
  change a < t at ha
  change t < b at hb
  rw [dist_comm, dist_eq_rdist, rdist_of_le (F.ge_antitone ha.le)] at hda
  have bx : F.gt b ≤ F.ge t := (F.gt_le_ge b).trans (F.ge_antitone hb.le)
  rw [dist_eq_rdist, rdist_of_le bx] at hdb
  refine ⟨Ioo a b, Ioo_mem_nhds ha hb, fun y hy => ?_⟩
  let Y := R (fun i => (f i).ge (y i))
  have lo : F.gt b ≤ Y :=
    (hf.lower b).trans (R.mono (hy.mono fun i hi => (f i).ge_antitone hi.2.le))
  have hi : Y ≤ F.ge a :=
    le_trans (R.mono (hy.mono fun i hi => (f i).ge_antitone hi.1.le)) (hf.upper a)
  rw [rdist_eq]
  refine (sub_le_sub (rk_mono (sup_le hi (F.ge_antitone ha.le)))
    (rk_mono (le_inf lo bx))).trans_lt ?_
  linarith only [hda,hdb]

variable (hu : ∀ x : ∀ i, L i, ∀ a, D (R x) < a → ∀ᶠ i in U.f, d i (x i) < a)
  (htop : Tendsto (fun i => d i ⊤) U.f (𝓝 (D ⊤)))

include hu htop

private lemma layer_local (hf : R.HasScore f F) {t}
    (ht : F.gt t = F.ge t) (hne : t ≠ 0) {r} (h : D.layer F t < r) :
    ∃ s ∈ 𝓝 t, ∀ᶠ i in U.f, ∀ y ∈ s, (d i).layer (f i) y ≤ r := by
  let b := if t ≤ 0 then D ⊤ else 0
  have hb : b ≠ ⊥ := by unfold b; split <;> simp
  have hb' : b ≠ ⊤ := by unfold b; split <;> simp
  have bs : Tendsto (fun i => if t ≤ 0 then d i ⊤ else 0) U.f (𝓝 b) := by
    by_cases ht : t ≤ 0
    · simpa [b, ht] using htop
    · simp only [b, ite_eq_right ht]
      exact tendsto_const_nhds
  have add : ContinuousAt (fun p : EReal × EReal => p.1 + p.2) (r,b) :=
    EReal.continuousAt_add (.inr hb) (.inr hb')
  have hr : Tendsto (fun i => r + if t ≤ 0 then d i ⊤ else 0) U.f (𝓝 (r + b)) :=
    add.tendsto.comp (tendsto_const_nhds.prodMk_nhds bs)
  change D (F.ge t) - b < r at h
  obtain ⟨a,ha,har⟩ := exists_between ((EReal.sub_lt_iff (.inl hb) (.inl hb')).mp h)

  let := Ranked.metricSpace M
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp
    (upperSemicontinuousAt_iff.mp
      (upperSemicontinuous_iff.mp D.upperSemicontinuous _) _ ha)
  obtain ⟨s,hs,hclose⟩ := interval hf ht hδ
  let v := {y : ℝ | y ≤ 0 ↔ t ≤ 0}
  have hv : v ∈ 𝓝 t := by
    rcases lt_or_gt_of_ne hne with ht | ht
    · exact mem_of_superset (ge_mem_nhds ht) fun _ hy => iff_of_true hy ht.le
    · exact mem_of_superset (lt_mem_nhds ht) fun _ hy => iff_of_false (not_le_of_gt hy) ht.not_ge
  refine ⟨s ∩ v, inter_mem hs hv, U.eventually_forall.mpr fun y => ?_⟩
  by_cases hy : ∀ᶠ i in U.f, y i ∈ s
  · have hz := hd (show dist (R (fun i => (f i).ge (y i))) (F.ge t) < δ by rw [dist_eq_rdist]; exact hclose y hy)
    filter_upwards [hu (fun i => (f i).ge (y i)) _ hz, hr.eventually (lt_mem_nhds har)]
      with i hi har' hys
    have sign : y i ≤ 0 ↔ t ≤ 0 := hys.2
    rw [Degree.layer, if_congr sign rfl rfl]
    exact (EReal.sub_lt_of_lt_add (hi.trans har')).le
  · filter_upwards [Ultrafilter.eventually_not.mpr hy] with i hi hi'
    exact (hi hi'.1).elim

lemma limsup_lovasz_le_of_majorant (hf : R.HasScore f F)
    {g : ℝ → ℝ} (hg : Integrable g volume)
    (hdom : ∀ᶠ i in U.f, ∀ t, (d i).layer (f i) t ≤ g t) :
    limsup (fun i => (d i).lovasz (f i)) U.f ≤ D.lovasz F := by
  apply limsup_eIntegral_le_of_local
    (fun _ => (Degree.measurable_layer ..).aemeasurable)
    (Degree.measurable_layer ..).aemeasurable hg hdom
  have good : ∀ᵐ t ∂volume, F.gt t = F.ge t :=
    F.countable_gt_ne_ge.measure_zero _
  filter_upwards [good, Measure.ae_ne volume (0 : ℝ)] with t ht hne r hr
  exact layer_local hu htop hf ht hne hr

lemma limsup_lovasz_le_neutral (hf : R.HasScore f F)
    (hn : ∀ᶠ i in U.f, (d i).Neutral) :
    limsup (fun i => (d i).lovasz (f i)) U.f ≤ D.lovasz F :=
  limsup_lovasz_le_of_majorant hu htop hf (g := fun _ => 0) (integrable_zero ..)
    (hn.mono fun _ h t => by rw [EReal.coe_zero]; exact h.layer_nonpos _ _)

lemma limsup_lovasz_le_bounded (hf : R.HasScore f F) (hb : U.SBounded f) :
    limsup (fun i => (d i).lovasz (f i)) U.f ≤ D.lovasz F := by
  obtain ⟨a,b,hf'⟩ := hb
  obtain ⟨B₀,hB₀⟩ := D.bounded
  obtain ⟨B,hB⟩ := exists_gt B₀
  obtain ⟨C,_,hC⟩ := EReal.exists_between_coe_real
    (show ⊥ < D ⊤ from bot_lt_iff_ne_bot.mpr D.top_ne_bot)
  have uniform : ∀ᶠ i in U.f, ∀ x, d i x < B :=
    U.eventually_forall.mpr fun x => hu x _ ((hB₀ _).trans_lt (EReal.coe_lt_coe hB))
  -- As in Degree.exists_layer_bound, with uniform parameters.
  apply limsup_lovasz_le_of_majorant hu htop hf
    (g := (Ioc (min a 0) (max b 0)).indicator (fun _ => B + |C|))
  · exact (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
  filter_upwards [hf', uniform, htop.eventually (le_mem_nhds hC)] with i hi hd hlo t
  rw [Degree.layer]
  by_cases ht : t ∈ Ioc (min a 0) (max b 0)
  · rw [indicator_of_mem ht, EReal.coe_add, sub_eq_add_neg]
    refine add_le_add (hd _).le ?_
    split
    · refine (EReal.neg_le_neg_iff.mpr hlo).trans ?_
      rw [← EReal.coe_neg]
      exact EReal.coe_le_coe_iff.mpr (neg_le_abs _)
    · rw [neg_zero]
      exact EReal.coe_nonneg.mpr (abs_nonneg _)
  rw [indicator_of_notMem ht, EReal.coe_zero, EReal.sub_nonpos]
  rcases le_or_gt t (min a 0) with hl | hl
  · obtain ⟨hta, ht0⟩ := le_min_iff.mp hl
    have : (f i).ge t = ⊤ := top_unique <| by simpa [hta] using hi.1 t
    rw [ite_eq_left ht0, this]
  · have hh : max b 0 < t := not_le.mp fun h => ht ⟨hl,h⟩
    obtain ⟨htb, ht0⟩ := max_lt_iff.mp hh
    have : (f i).ge t = ⊥ := bot_unique <| by simpa [htb.not_ge] using hi.2 t
    rw [ite_eq_right ht0.not_ge, this, Degree.bot]

end OAI.NumberTheory.Langlands.RankLimit.HasScore
