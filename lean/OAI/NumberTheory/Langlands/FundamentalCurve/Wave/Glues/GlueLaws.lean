module

public import OAI.NumberTheory.Langlands.WaveTower
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Laws
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.GlueBasic
import OAI.NumberTheory.Langlands.UDual.PoleComp
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Push.PushBasic
import OAI.NumberTheory.Langlands.WaveLieBasic
import OAI.NumberTheory.Langlands.UDual.DualDescent
import OAI.NumberTheory.Langlands.URep.CylChar
import OAI.NumberTheory.Langlands.Cyl
import OAI.NumberTheory.Langlands.LieInstance
import OAI.NumberTheory.Langlands.DistributionCongr

/-! Laws of glued waves. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave

open Function _root_.MeasureTheory TimeGroup

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    [V : ∀ q : LieQuotient K, Wave q.G]
    [w : Wave K]

omit [IsTopologicalGroup K] [CompactSpace K] [T2Space K] in
public theorem Glues.marginal (h : Glues V w)
    (b : ∀ q : LieQuotient K, Laws q.G) :
    ((omega K).map (fun z => z.1.toAdd)).restrict (Set.Ioi 0) = betaMeasure Set.univ := by
  let q : LieQuotient K := ⊥
  have h1 : Measurable (fun z : TimeGroup K => z.1.toAdd) :=
    Continuous.measurable (by exact continuous_fst)
  have h2 : Measurable (fun z : TimeGroup q.G => z.1.toAdd) :=
    Continuous.measurable (by exact continuous_fst)
  rw [← (b q).marginal, ← (h.push q).omega_eq]
  refine Measure.ext fun s hs => ?_
  have ht := hs.inter (measurableSet_Ioi (a := (0 : ℝ)))
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs, Measure.map_apply h1 ht,
    Measure.map_apply h2 ht,
    mapOffOne_apply (map_continuous _).measurable (h2 ht)
      (fun h => lt_irrefl (0 : ℝ) h.2)]
  rfl

public theorem Glues.laws [SecondCountableTopology K] (h : Glues V w)
    (b : ∀ q : LieQuotient K, Laws q.G)
    (d : ∀ q : LieQuotient K, IsCentralDistribution (L q.G)) : Laws K where
  basic := h.basic fun q => (b q).basic
  nonneg hf hp h1 := by
    obtain ⟨q, u, hu, rfl⟩ := (desc_test hf).exists
    simp only [comp_apply, map_one] at h1
    rw [(h.push q).dist_eq hu]
    refine (b q).nonneg hu (fun z => ?_) h1
    obtain ⟨x, rfl⟩ := map_surjective q.proj_surjective z
    exact hp x
  distribution q := (d q).congr fun _ hf => ((h.push q).dist_eq (cylTest_iff.mpr hf)).symm
  freq_ne_zero ρ := by
    obtain ⟨q, σ, rfl⟩ := ρ.eventually_comp_proj.exists
    rw [(h.push q).freq_comp]
    exact (b q).freq_ne_zero σ
  reflection ρ σ e := by
    obtain ⟨q, ⟨τ, rfl⟩, ξ, rfl⟩ := (ρ.eventually_comp_proj.and σ.eventually_comp_proj).exists
    rw [(h.push q).freq_comp, (h.push q).freq_comp]
    refine (b q).reflection τ ξ (fun g => ?_)
    obtain ⟨x, rfl⟩ := q.proj_surjective g
    simpa only [UDual.char_comp] using e x
  spectral := by
    constructor
    · intro ρ
      obtain ⟨q, σ, rfl⟩ := ρ.eventually_comp_proj.exists
      rw [(h.push q).freq_comp]
      exact (b q).spectral.bound σ
    intro ρ f hf hc
    obtain ⟨q, σ, rfl⟩ := ρ.eventually_comp_proj.exists
    rw [UDual.homDim_comp, (h.push q).freq_comp, ← (b q).spectral.formula σ hf hc]
    have hg : CylTest (fun z : TimeGroup q.G => f z.1.toAdd * σ.char z.2) :=
      (cylTest_of_time hf hc).mul_right σ.urep.cylSmooth_char_snd
    simp only [UDual.char_comp]
    exact (h.push q).dist_eq hg
  marginal := h.marginal b

end OAI.NumberTheory.Langlands.FundamentalCurve.Wave
