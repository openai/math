module

public import OAI.NumberTheory.Langlands.Profile.ShadowBasic
import Mathlib.Topology.UrysohnsLemma

/-! Continuous strict roofs between compact and open constraints. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Profile

open Set TimeGroup

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G]
  [CompactSpace G] [T2Space G] [BorelSpace G]

theorem IsRoof.exists_cover {S U : Set (TimeGroup G × ℝ)}
    (hS : IsRoof S) (hU : IsOpen U) (hs : S ⊆ U) :
    ∃ A : Profile G, Continuous A ∧ A.Covers S ∧ A.shadow ⊆ U := by
  refine hS.compact.induction_on
    (p := fun K => ∃ A : Profile G, Continuous A ∧ A.Covers K ∧ A.shadow ⊆ U) ?_ ?_ ?_ ?_
  · exact ⟨0, continuous_const, fun _ h => h.elim, by simp⟩
  · rintro _ _ h ⟨A, hA, hh, hu⟩
    exact ⟨A, hA, fun p hp => hh p (h hp), hu⟩
  · rintro _ _ ⟨A, hA, hh, hu⟩ ⟨B, hB, hg, hv⟩
    refine ⟨A ⊔ B, hA.sup hB, ?_, by rw [shadow_sup]; exact union_subset hu hv⟩
    rintro p (hp|hp)
    · exact (hh p hp).trans_le le_sup_left
    · exact (hg p hp).trans_le le_sup_right
  · rintro ⟨x, t⟩ hp
    have ht : 0 ≤ t := hS.nonneg hp
    have hs' : ({x} : Set (TimeGroup G)) ×ˢ Icc 0 t ⊆ U := by
      rintro ⟨_, r⟩ ⟨rfl : _ = x, hr⟩
      exact hs (hS.down hp hr)
    obtain ⟨V, J, hV, hJ, hx, hj, hv⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_Icc hU hs'
    obtain ⟨W, hW, hxw, hw, -⟩ :=
      exists_open_between_and_isCompact_closure isCompact_singleton hV hx
    obtain ⟨f, fx, fW, fK, fb⟩ := exists_continuous_one_zero_of_isCompact
      isCompact_singleton hW.isClosed_compl (disjoint_compl_right.mono_left hxw)
    obtain ⟨r, htr, hr⟩ := exists_Ico_subset_of_mem_nhds
      (hJ.mem_nhds (hj ⟨ht, le_rfl⟩)) (exists_gt t)
    obtain ⟨s, hs, hsr⟩ := exists_between htr
    have hs0 : 0 ≤ s := ht.trans hs.le
    have cf : Continuous (fun y => s * f y) := continuous_const.mul f.continuous
    have fp y : 0 ≤ s * f y := mul_nonneg hs0 (fb y).1
    have fs y : s * f y ≤ s := mul_le_of_le_one_right hs0 (fb y).2
    let A : Profile G :=
      ⟨_, ⟨cf.measurable, fK.mul_left (f := fun _ => s),
          ⟨s, fun y => by rw [Real.norm_of_nonneg (fp y)]; exact fs y⟩⟩, fp⟩
    have hc : Continuous A := cf
    refine ⟨{p | p.2 < A p.1}, mem_nhdsWithin_of_mem_nhds ?_, A, hc, fun _ h => h, ?_⟩
    · apply (isOpen_lt continuous_snd (hc.comp continuous_fst)).mem_nhds
      change t < s * f x
      rw [show f x = 1 from fx rfl, mul_one]
      exact hs
    · intro p hp
      have hy := A.fst_shadow hp
      have hsupp : tsupport A ⊆ closure W := closure_mono <| by
        intro y hy
        by_contra h
        apply hy
        change s * f y = 0
        rw [show f y = 0 from fW h, mul_zero]
      refine hv ⟨hw (hsupp hy), ?_⟩
      rcases le_total p.2 t with h|h
      · exact hj ⟨A.isRoof_shadow.nonneg hp, h⟩
      · exact hr ⟨h, lt_of_le_of_lt ((A.le_of_shadow hp hc.continuousAt).trans (fs _)) hsr⟩
section Shrink

open Filter Topology Metric

/-- A family of sets is eventually inside each neighborhood of a set. -/
def ShrinksTo {ι X : Type*} [TopologicalSpace X] (f : ι → Set X) (l : Filter ι) (s : Set X) :=
  ∀ u, IsOpen u → s ⊆ u → ∀ᶠ i in l, f i ⊆ u

theorem IsRoof.shrinksTo [SecondCountableTopology G] {S : Set (TimeGroup G × ℝ)}
    (hS : IsRoof S) :
    ∃ A : ℕ → Profile G, (∀ n, Continuous (A n)) ∧ (∀ n, (A n).Covers S) ∧
      ShrinksTo (fun n => (A n).shadow) atTop S := by
  let : MetricSpace (TimeGroup G × ℝ) := TopologicalSpace.metrizableSpaceMetric _
  obtain ⟨u, -, hu, hu'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose A hc hh hv using fun i =>
    hS.exists_cover isOpen_thickening (self_subset_thickening (hu i) S)
  refine ⟨A, hc, hh, ?_⟩
  intro t ht hs
  obtain ⟨δ, hδ, hd⟩ := hS.compact.exists_thickening_subset_open ht hs
  filter_upwards [hu'.eventually_le_const hδ] with i hi
  exact (hv i).trans ((thickening_mono hi S).trans hd)

namespace ShrinksTo

variable {ι X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {l : Filter ι} {f : ι → Set X} {s : Set X}

theorem const (l : Filter ι) (s : Set X) : ShrinksTo (fun _ => s) l s :=
  fun _ _ hs => .of_forall fun _ => hs
theorem image (hf : ShrinksTo f l s) {g : X → Y} (hg : Continuous g) :
    ShrinksTo (fun i => g '' f i) l (g '' s) := by
  intro _ hu hs
  filter_upwards [hf _ (hu.preimage hg) (image_subset_iff.mp hs)] with i hi
  exact image_subset_iff.mpr hi

theorem prod (hf : ShrinksTo f l s) {g : ι → Set Y} {t : Set Y} (hg : ShrinksTo g l t)
    (hs : IsCompact s) (ht : IsCompact t) :
    ShrinksTo (fun i => f i ×ˢ g i) l (s ×ˢ t) := by
  intro u hu h
  obtain ⟨v, w, hv, hw, hsv, htw, huv⟩ := generalized_tube_lemma hs ht hu h
  filter_upwards [hf _ hv hsv, hg _ hw htw] with i hi hj
  exact (prod_mono hi hj).trans huv

omit [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem grow [Group G] [IsTopologicalGroup G] {f g : ι → Set (TimeGroup G × ℝ)} {S T}
    (hf : ShrinksTo f l S) (hg : ShrinksTo g l T) (hs : IsCompact S) (ht : IsCompact T) :
    ShrinksTo (fun i => grow (f i) (g i)) l (grow S T) := by
  simp only [Profile.grow, ← image_prod]
  exact (hf.prod hg hs ht).image (continuous_rise continuous_fst continuous_snd)

omit [CompactSpace G] [T2Space G] [BorelSpace G] in
theorem covers {f : ι → Set (TimeGroup G × ℝ)} {S} (hf : ShrinksTo f l S)
    {A : Profile G} (hc : LowerSemicontinuous A) (h : A.Covers S) :
    ∀ᶠ i in l, A.Covers (f i) := by
  have ho : IsOpen {p : TimeGroup G × ℝ | p.2 < A p.1} := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    obtain ⟨r, hl, hr⟩ := exists_between (show p.2 < A p.1 from hp)
    refine Filter.mem_of_superset
      (((hc.isOpen_preimage r).prod isOpen_Iio).mem_nhds ⟨hr, hl⟩) ?_
    exact fun q hq => show q.2 < A q.1 from (show q.2 < r from hq.2).trans hq.1
  filter_upwards [hf _ ho h] with i hi
  exact hi

omit [CompactSpace G] [BorelSpace G] in
theorem tendsto_eval {f : ι → Profile G} {S}
    (hf : ShrinksTo (fun i => (f i).shadow) l S)
    (hg : ∀ᶠ i in l, (f i).Covers S) (hs : IsRoof S) (x) :
    Tendsto (fun i => f i x) l (𝓝 (roof S x)) := by
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [hg] with i hi
    rcases lt_or_ge 0 (roof S x) with h|h
    · exact ha.trans (hi _ (hs.roof_mem h))
    · exact lt_of_lt_of_le (lt_of_lt_of_le ha h) ((f i).nonneg x)
  · have hu : S ⊆ ({x} ×ˢ Ici a)ᶜ := by
      rintro ⟨_, y⟩ h ⟨rfl : _ = x, hy⟩
      exact ha.not_ge (le_trans hy (hs.le_roof h))
    filter_upwards [hf _ (isClosed_singleton.prod isClosed_Ici).isOpen_compl hu] with i hi
    by_contra! hx
    have hp : 0 < f i x := (hs.roof_nonneg x).trans_lt (ha.trans_le hx)
    exact hi ((f i).shadow_mem hp) ⟨rfl, hx⟩

end ShrinksTo
end Shrink
end OAI.NumberTheory.Langlands.Profile
