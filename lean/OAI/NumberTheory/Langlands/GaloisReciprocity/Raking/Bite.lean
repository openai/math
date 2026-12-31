module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Raking.Tines
public import OAI.NumberTheory.Langlands.Profile.Rectangle
import OAI.NumberTheory.Langlands.Profile.Tightening
import OAI.NumberTheory.Langlands.Profile.ZoomBasic

/-!
# Finding a rectangle with one prescribed mass

Use a strict compact shadow under a lower semicontinuous profile.
-/

public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Raking

open Profile TimeGroup Filter Set _root_.MeasureTheory
open scoped Topology NNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G]

private theorem open_lt_lsc {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : LowerSemicontinuous g) :
    IsOpen {x | f x < g x} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  obtain ⟨r, hr, hr'⟩ := exists_between (show f x < g x from hx)
  filter_upwards [hf.continuousAt.eventually (gt_mem_nhds hr), hg x r hr']
    with y hy hy' using lt_trans hy hy'

omit [T2Space G] [SecondCountableTopology G] [CompactSpace G] in
private theorem dual_lsc {f : Profile G} (hf : LowerSemicontinuous f) :
    LowerSemicontinuous f.dual := by
  refine lowerSemicontinuous_iff_isOpen_preimage.mpr fun y => ?_
  simp_rw [preimage, mem_Ioi, dual_apply, lt_div_iff₀ (scale_pos _)]
  exact open_lt_lsc (continuous_const.mul continuous_scale) (hf.comp continuous_inv)

set_option backward.isDefEq.respectTransparency.types false in
omit [SecondCountableTopology G] in
private theorem nib {V : Set (TimeGroup G × ℝ)} (h : V ∈ 𝓝 (1, 0)) :
    ∃ J : Profile G, 0 < J.mass ∧ ∀ y, 0 < J y → (y, J y) ∈ V := by
  obtain ⟨U, hU, R, hR, hs⟩ := mem_nhds_prod_iff.mp h
  have : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ r ∈ R :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hR)
  obtain ⟨r, hr, hrR⟩ := this.exists
  obtain ⟨S, hc, hS, hsu⟩ :=
    exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hU)
  refine ⟨strip hc.measurableSet hc.closure ⟨r, hr.le⟩, ?_, ?_⟩
  · rw [mass_strip]
    exact mul_pos (ENNReal.toReal_pos ((kappa G).measure_pos_of_mem_nhds
      (mem_interior_iff_mem_nhds.mp hS)).ne' hc.measure_lt_top.ne) hr
  · simp only [coe_strip]
    intro y hy
    by_cases h : y ∈ S
    · rw [indicator_of_mem h]
      exact hs ⟨interior_subset (hsu h), hrR⟩
    · rw [indicator_of_notMem h] at hy
      exact (lt_irrefl _ hy).elim

theorem bite {f : Profile G} (hf : LowerSemicontinuous f)
    {m e : ℝ} (hm : 0 ≤ m) (h : m < f.mass) (he : 0 < e) :
    ∃ H J, f.Rect H J ∧ H.mass = m ∧ 0 < J.mass ∧ J.mass ≤ e := by
  obtain ⟨u, hu, hu', hu''⟩ := exists_seq_strictMono_tendsto' (zero_lt_one (α := ℝ≥0))
  obtain ⟨F, hF⟩ := f.exists_tightening' (kappa G) hu.monotone hu' hu''
  obtain ⟨n, hn⟩ := ((continuous_mass.continuousAt.tendsto.comp hF.tendsto).eventually
    (lt_mem_nhds h)).exists
  have hc : IsCompact (F n).subgraph := by
    rw [← (hF.tight n).shadow_eq]
    exact (F n).isRoof_shadow.compact

  let S := TimeGroup G × ℝ
  let diff (p : S × S) := p.1.1 * p.2.1⁻¹
  let U : Set (S × S) := {p | p.1.2 + p.2.2 / scale (diff p) < f (diff p)}
  have hd : Continuous diff :=
    continuous_fst.fst.mul continuous_snd.fst.inv
  have hop : IsOpen U := open_lt_lsc
    (continuous_fst.snd.add (continuous_snd.snd.div (continuous_scale.comp hd)
      (fun _ => (scale_pos _).ne'))) (hf.comp hd)
  have hsub : (F n).subgraph ×ˢ {(1, 0)} ⊆ U := by
    rintro ⟨⟨x, r⟩, _⟩ ⟨⟨hx, -, hr⟩, rfl : _ = (1, 0)⟩
    have hx' : 0 < f x := hx.trans_le (hF.le n x)
    have hr' : r < f x := (hr.trans (hF.bound n x)).trans_lt
      (mul_lt_of_lt_one_left hx' (hF.strict n))
    simpa [U, S, diff] using hr'
  obtain ⟨_, _, _, hv, hmem, h1, hle⟩ := generalized_tube_lemma hc isCompact_singleton hop hsub
  obtain ⟨J, hj, hj'⟩ := nib (hv.mem_nhds (singleton_subset_iff.mp h1))
  have hr : f.Rect (F n) J := by
    intro x y hx hy
    exact le_of_lt (hle (a := ((x, F n x), (y, J y)))
      ⟨hmem ⟨hx, hx.le, le_rfl⟩, hj' _ hy⟩)
  obtain ⟨H, hH, hHm⟩ := trim (F n) hm hn.le
  obtain ⟨I, hI, hIm⟩ := trim J (lt_min he hj).le (min_le_right ..)
  exact ⟨H, I, hr.mono le_rfl hH hI, hHm, by rw [hIm]; exact lt_min he hj,
    hIm.le.trans (min_le_left ..)⟩

theorem bite' {f : Profile G} (hf : LowerSemicontinuous f)
    {m e : ℝ} (hm : 0 ≤ m) (h : m < f.moment) (he : 0 < e) :
    ∃ H J, f.Rect J H ∧ H.mass = m ∧ 0 < J.mass ∧ J.mass ≤ e := by
  obtain ⟨H, J, hr, hh⟩ := bite (dual_lsc hf) hm (by rwa [mass_dual]) he
  exact ⟨H, J, rect_dual.mp hr, hh⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Raking
