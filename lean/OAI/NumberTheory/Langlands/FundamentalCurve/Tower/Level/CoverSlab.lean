module

public import OAI.NumberTheory.Langlands.FundamentalCurve.DeepDiagonal
public import OAI.NumberTheory.Langlands.RectangularProfile
public import OAI.NumberTheory.Langlands.Profile.Pull
public import OAI.NumberTheory.Langlands.Profile.Thin

/-!
# Uniform diagonal covering geometry for slabs
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open Langlands

open Langlands.TimeGroup Filter
open scoped Topology

private theorem slab_at {G : Type} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
    {a b c : ℝ} (hc : 0 ≤ c) {z : TimeGroup G} (h : z.1.toAdd ∈ Set.Ioc a b) :
    Profile.slab a b c z = c :=
  (Profile.bar_mem MeasurableSet.univ _ (mem_rect.mpr ⟨h, trivial⟩)).trans (max_eq_left hc)

private theorem slab_mem {G : Type} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
    {a b c : ℝ} {z : TimeGroup G} (h : 0 < Profile.slab a b c z) :
    z.1.toAdd ∈ Set.Ioc a b := by
  by_contra hn
  exact h.ne' (Profile.bar_notMem _ _ (fun hh => hn hh.1))

variable {B : Base} {T : Tower B} (L : T.Level)

private theorem slab_geometry (a : ℝ) {t m e : ℝ}
    (ht : 0 < t) (hm : m ≤ t) (he : 0 ≤ e - 2*t) :
    let x : Profile L.K := .slab a (a+1) (e-m)
    let g : Profile L.K := .slab (-t) t t
    let b : Profile T.K := .slab (a+t) (a+1-t) (Real.exp (-t) * (e - 2*t))
    L.CoversDiagonal x g b ∧ b ≤ x.pull L.proj := by
  intro x g b
  have h (z) (hz : 0 < b z) (w) (hw : 0 < g w) :
      b z ≤ scale w * (x (w * TimeGroup.map L.proj z) - g w) := by
    have zw : (w * TimeGroup.map L.proj z).1.toAdd ∈ Set.Ioc a (a+1) := by
      change a < w.1.toAdd + z.1.toAdd ∧ _ + z.1.toAdd ≤ a + 1
      obtain ⟨hz₁,hz₂⟩ := slab_mem hz
      obtain ⟨hw₁,hw₂⟩ := slab_mem hw
      constructor <;> linarith only [hz₁,hz₂,hw₁,hw₂]
    unfold b x g
    rw [slab_at (mul_nonneg (Real.exp_pos _).le he) (slab_mem hz),
        slab_at (by linarith) zw, slab_at ht.le (slab_mem hw)]
    exact mul_le_mul (Real.exp_le_exp.mpr (slab_mem hw).1.le)
      (by linarith) he (scale_pos _).le
  refine ⟨Eventually.of_forall h, fun z => ?_⟩

  rcases le_or_gt (b z) 0 with hz | hz
  · exact hz.trans ((x.pull L.proj).nonneg z)
  have hg : 0 < g 1 := ht.trans_eq (slab_at ht.le ⟨neg_neg_of_pos ht, ht.le⟩).symm
  have hh := h z hz 1 hg
  rw [scale_one, one_mul, one_mul] at hh
  exact hh.trans (sub_le_self _ hg.le)

private theorem choose_t {e ε : ℝ} (he : 0 < e) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ 2*t ≤ min 1 e ∧ 2*t*t < e ∧
      e - ε ≤ (1 - 2*t) * (Real.exp (-t) * (e - 2*t)) := by
  have h₁ : ContinuousAt (fun t : ℝ => 2*t) 0 := by fun_prop
  have h₂ : ContinuousAt (fun t : ℝ => 2*t*t) 0 := by fun_prop
  have h₃ : ContinuousAt (fun t : ℝ => (1 - 2*t) * (Real.exp (-t) * (e - 2*t))) 0 := by fun_prop
  refine Eventually.exists (f := 𝓝[>] (0 : ℝ))
    ((eventually_mem_nhdsWithin).and (Eventually.filter_mono nhdsWithin_le_nhds ?_))
  exact (h₁.eventually (ge_mem_nhds (by simpa using lt_min zero_lt_one he))).and
    ((h₂.eventually (gt_mem_nhds (by simpa using he))).and
      (h₃.eventually (le_mem_nhds (by simpa using hε))))

theorem kiln_slab {e ε : ℝ} (he : 0 < e) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧
      let g : Profile L.K := .slab (-t) t t
      g.mass < e ∧ (∀ᶠ f in Profile.thin T.K, f ≤ g.pull L.proj) ∧
      ∀ (a m : ℝ), m ≤ t →
        let x : Profile L.K := .slab a (a+1) (e-m)
        ∃ b, L.CoversDiagonal x g b ∧ b ≤ x.pull L.proj ∧ e - ε ≤ b.mass := by
  obtain ⟨t,ht,ht',hm,h⟩ := choose_t he hε
  obtain ⟨ht1,hte⟩ := le_min_iff.mp ht'
  have het : 0 ≤ e - 2*t := sub_nonneg.mpr hte
  refine ⟨t, ht, ?_, ?_, ?_⟩
  · rwa [Profile.mass_slab, show t - -t = 2*t by ring, max_eq_left (by positivity),
        max_eq_left ht.le]
  · let U : Set (TimeGroup T.K) := {z | z.1.toAdd ∈ Set.Ioc (-t) t}
    have hu : U ∈ 𝓝 1 :=
      continuous_fst.toAdd.continuousAt.preimage_mem_nhds (Ioc_mem_nhds (neg_neg_of_pos ht) ht)
    refine Profile.eventually_thin.mpr ⟨U, hu, t, ht, fun f hf z => ?_⟩
    rw [Profile.pull_apply]
    rcases le_or_gt (f z) 0 with hz | hz
    · exact hz.trans (Profile.nonneg _ _)
    obtain ⟨hs,hf⟩ := Profile.thin_one.mp hf
    exact (hf z).trans_eq (slab_at ht.le (hs hz.ne')).symm
  · intro a m hm
    have hb := L.slab_geometry a ht hm het
    refine ⟨_, hb.1, hb.2, ?_⟩
    rwa [Profile.mass_slab, show a + 1 - t - (a+t) = 1 - 2*t by ring,
      max_eq_left (sub_nonneg.mpr ht1), max_eq_left (mul_nonneg (Real.exp_pos _).le het)]

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
