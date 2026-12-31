module

public import OAI.NumberTheory.Langlands.Profile.Weight
public import OAI.NumberTheory.Langlands.Profile.LayerInduction
import OAI.NumberTheory.Langlands.Profile.Continuous

/-!
# Approximating profiles with a margin
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Profile

open Filter Function _root_.MeasureTheory TimeGroup
open scoped Topology

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G]

/-- A strict continuous minorant. -/
structure Margin (c f : Profile G) : Prop where
  continuous : Continuous c
  le : c ≤ f
  lsc : LowerSemicontinuous f
  lt : ∀ x ∈ tsupport c, c x < f x

variable {f c : Profile G}

lemma Margin.tsupp (h : c.Margin f) : tsupport c ⊆ support f :=
  fun _ hx => ((c.nonneg _).trans_lt (h.lt _ hx)).ne'

lemma Margin.uniform (h : c.Margin f)
    {Y : Type*} [TopologicalSpace Y] {p : Y}
    (F : Y → TimeGroup G → TimeGroup G) (Fc : Continuous (uncurry F)) (e : F p = id) :
    ∃ δ > (0 : ℝ), ∀ᶠ y in 𝓝 p, ∀ x ∈ tsupport c, c x + δ < f (F y x) := by
  let o : Set ((ℝ × Y) × TimeGroup G) :=
    {z | c z.2 + z.1.1 < f (F z.1.2 z.2)}
  have ho : IsOpen o := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨a,ha,hb⟩ := exists_between (show c z.2 + z.1.1 < f (F z.1.2 z.2) from hz)
    filter_upwards [((h.continuous.comp continuous_snd).add continuous_fst.fst).continuousAt
      (x := z) (gt_mem_nhds ha),
      (Fc.comp (continuous_fst.snd.prodMk continuous_snd)).continuousAt
      (x := z) (h.lsc _ a hb)] with w h₁ h₂
    exact (show c w.2 + w.1.1 < a from h₁).trans (show a < f (F w.1.2 w.2) from h₂)
  have hsub : {(0,p)} ×ˢ tsupport c ⊆ o := by
    rintro ⟨_,x⟩ ⟨rfl,hx⟩
    change c x + 0 < f (F p x)
    rw [add_zero, e]
    exact h.lt _ hx
  obtain ⟨s,t,hs,_,hz,ht,hst⟩ := generalized_tube_lemma isCompact_singleton
    c.hasCompactSupport ho hsub
  have hz' := hs.mem_nhds (hz (Set.mem_singleton _))
  rw [nhds_prod_eq] at hz'
  obtain ⟨u,hu,v,hv,k⟩ := mem_prod_iff.mp hz'
  obtain ⟨δ,hδ,hd⟩ := (eventually_mem_nhdsWithin.and
    (show u ∈ 𝓝[>] 0 from mem_nhdsWithin_of_mem_nhds hu)).exists
  exact ⟨δ,hδ,eventually_of_mem hv fun y hy x hx =>
    hst (show ((δ,y),x) ∈ s ×ˢ t from ⟨k ⟨hd,hy⟩,ht hx⟩)⟩

variable [Group G] [IsTopologicalGroup G]

lemma Margin.uniform_left (h : c.Margin f) :
    ∃ δ > (0 : ℝ), ∀ᶠ y in 𝓝 1, ∀ x ∈ tsupport c, c x + δ < f (y*x) :=
  h.uniform _ continuous_mul (funext one_mul)

lemma Margin.uniform_right (h : c.Margin f) :
    ∃ δ > (0 : ℝ), ∀ᶠ y in 𝓝 1, ∀ x ∈ tsupport c, c x + δ < f (x*y) :=
  h.uniform (fun y x => x*y) (continuous_snd.mul continuous_fst) (funext mul_one)

variable [BorelSpace G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]

lemma exists_margin (hf : LowerSemicontinuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ c, Margin c f ∧ dist c f < ε := by
  obtain ⟨c,a,b,d,e⟩ := exists_continuous_minorant (Eventually.of_forall hf) hε
  exact ⟨c,⟨a,b,hf,d⟩,e⟩

lemma exists_margin_moment (hf : LowerSemicontinuous f) {a : ℝ} (ha : a < f.moment) :
    ∃ c, Margin c f ∧ a < c.moment := by
  have h := continuousOn_moment f.hasCompactSupport f
    (show support f ⊆ tsupport f from subset_closure) (lt_mem_nhds ha)
  obtain ⟨ε,he,h⟩ := Metric.mem_nhdsWithin_iff.mp h
  obtain ⟨c,hc,hd⟩ := exists_margin hf he
  exact ⟨c,hc,h ⟨hd,(subset_closure.trans hc.tsupp).trans subset_closure⟩⟩

lemma Cell.open_approx (U : Cell G) {s : Set (TimeGroup G)} (hs : IsOpen s)
    (hu : closure (U : Set (TimeGroup G)) ⊆ s) {b : ℝ} (hb : U.size < b) :
    ∃ V : Cell G, U ≤ V ∧ IsOpen (V : Set (TimeGroup G)) ∧
      closure (V : Set (TimeGroup G)) ⊆ s ∧ V.size < b := by
  obtain ⟨v,hv,h,k,hc⟩ := exists_open_between_and_isCompact_closure U.compact hs hu
  obtain ⟨w,hw,ho,hb⟩ := Set.exists_isOpen_lt_of_lt _ _
    ((ENNReal.lt_ofReal_iff_toReal_lt U.measure_lt_top.ne).mpr hb)
  have hi := closure_mono (Set.inter_subset_left (s := v) (t := w))
  let V : Cell G := ⟨v ∩ w,(hv.inter ho).measurableSet,
    hc.of_isClosed_subset isClosed_closure hi⟩
  exact ⟨V, Set.subset_inter (subset_closure.trans h) hw, hv.inter ho, hi.trans k,
    (ENNReal.lt_ofReal_iff_toReal_lt V.measure_lt_top.ne).mp
      ((measure_mono Set.inter_subset_right).trans_lt hb)⟩

lemma exists_lsc_approx (f : Profile G) {s : Set (TimeGroup G)} (hs : IsOpen s)
    (hk : tsupport f ⊆ s) {T : ℝ} (hT : ∀ z, f z ≤ T) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Profile G, LowerSemicontinuous g ∧ tsupport g ⊆ s ∧ (∀ z, g z ≤ T) ∧
      dist f g < ε := by
  let C := {g : Profile G | LowerSemicontinuous g ∧ tsupport g ⊆ s ∧ ∀ z, g z ≤ T}
  suffices f ∈ closure C by
    obtain ⟨g,⟨h,k,a⟩,e⟩ := Metric.mem_closure_iff.mp this ε hε
    exact ⟨g,h,k,a,e⟩
  have hz : (0 : Profile G) ∈ C :=
    ⟨lowerSemicontinuous_const, by simp [coe_zero],
      fun z => (f.nonneg z).trans (hT z)⟩
  refine f.layer_induction (· ∈ closure C) (subset_closure hz) ?_ ?_ isClosed_closure
  · intro g h _ _ _ hp hq
    have m : Set.MapsTo (fun p => p.1 ⊔ p.2) (C ×ˢ C) C := by
      rintro ⟨u,v⟩ ⟨⟨a,b,c⟩,d,e,k⟩
      refine ⟨a.sup d, ?_, fun z => sup_le (c z) (k z)⟩
      change closure (↑(u ⊔ v).suppCell) ⊆ s
      rw [suppCell_sup, Cell.coe_sup, closure_union]
      exact Set.union_subset b e
    apply m.closure continuous_sup (x := (g,h))
    rw [closure_prod_eq]
    exact ⟨hp,hq⟩
  · intro U t a ht ha h
    by_cases hle : t ≤ T
    swap
    · have he : U.layer t ≤ 0 := Cell.layer_le.mpr fun z h' =>
        (hle (ha.le.trans ((h z h').trans (hT z)))).elim
      rw [le_bot_iff.mp he]
      exact subset_closure hz
    rw [Metric.mem_closure_iff]
    intro δ hδ
    have hU : (U : Set _) ⊆ support f := fun z h' =>
      (ht.trans (ha.trans_le (h z h'))).ne'
    obtain ⟨V,hv,ho,k,hb⟩ := U.open_approx hs ((closure_mono hU).trans hk)
      (lt_add_of_pos_right _ (div_pos hδ ht))
    refine ⟨V.layer t, ⟨Cell.lsc_layer ho _, (closure_mono (V.support_layer t)).trans k,
      fun _ => (V.layer_apply_le ht.le _).trans hle⟩, ?_⟩
    rw [dist_of_le (Cell.layer_mono hv le_rfl), V.mass_layer ht.le, U.mass_layer ht.le,
      ← sub_mul, ← lt_div_iff₀ ht, sub_lt_iff_lt_add']
    exact hb

end OAI.NumberTheory.Langlands.Profile
