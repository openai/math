module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung.RungAllPoints
public import OAI.NumberTheory.Langlands.FundamentalCurve.MeanBound

/-!
# Cocompact rank tail
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
variable (L : T.Level) {X Y Z : B.R.NG} {f : Mor X Y}

open _root_.Topology Filter WireSys.SubRightAct

theorem regular [Stations L] [Spot B.R] [L.CompactLaws] : L.wires.Regular where
  regular := ⟨fun h => (continuous_q h).continuousOn⟩



omit [SecondCountableTopology T.K] in
theorem tendsto_generic [CompactSpace (Point L.H)] :
    Tendsto Pt.toPoint (cocompact L.Pt) (𝓝 (Point.generic L.H)) := by
  intro U hU
  obtain ⟨V,h,hv,g⟩ := mem_nhds_iff.mp hU
  refine mem_cocompact.mpr ⟨Pt.toPoint ⁻¹' Vᶜ, ?_, ?_⟩
  · rw [Pt.embedding.isEmbedding.isCompact_iff,
        Set.image_preimage_eq_of_subset ?_]
    · exact hv.isClosed_compl.isCompact
    · rw [Pt.range]
      exact Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr g)
  · simpa only [Set.preimage_compl,compl_compl] using Set.preimage_mono (f := Pt.toPoint) h

theorem tail [Stations L] [CompactSpace (Point L.H)] : L.wires.Tail where
  tail {X Y} := by
    constructor
    intro f U hU
    change ∀ᶠ p in cocompact L.Pt, (s L).StrictAt p f → (s L).q p 0 f ∈ U
    by_cases h : (s L).rat f
    · obtain ⟨u,h,rfl⟩ := h
      simp only [obs_zero L _ h]
      rw [rank_lift,← Point.obsRank_generic h] at hU
      exact (((Point.continuous_obsRank ..).continuousAt.tendsto.comp
          (tendsto_generic L)).eventually (show ∀ᶠ x in _, x ∈ U from hU)).mono
        fun _ hp _ => hp
    · exact Eventually.of_forall fun _ hp => (h hp.rat).elim



private theorem frobenius {C : Ac} [Abel C] (ℓ : Length C ℝ)
    {X Y Z T : C} (f : Mor X Y) (g : Mor Y Z) (h : Mor Z T) :
    ℓ.rk (f ≫ₐ g) + ℓ.rk (g ≫ₐ h) ≤ ℓ.rk g + ℓ.rk (f ≫ₐ g ≫ₐ h) := by
  have k := ℓ.sb_mono (inf_le_inf_right h.ker (f.range_seq_le g))
  rw [← Mor.seq_assoc]
  linarith [ℓ.rk_seq_add (f ≫ₐ g) h, ℓ.rk_seq_add g h]

theorem sylvester : L.wires.Sylvester where
  sylvester f g h :=
    frobenius (len _) (B.R.ng.map f) (B.R.ng.map g) (B.R.ng.map h)


omit [SecondCountableTopology T.K] in
theorem tendsto_speed [L.LongWindow] (x : L.CompactPt) (U : L.H.C) :
    Tendsto (fun t => Dial.speed x.pt t U) atTop (𝓝 (L.H.rk U)) := by
  rw [Metric.tendsto_nhds]
  intro ε h
  filter_upwards [L.trace_atTop U ε h, eventually_gt_atTop 0] with t ht k
  rw [Dial.speed_compact _ k,Real.dist_eq]
  exact ht x


theorem long [Stations L] [L.LongWindow] : L.wires.LongView where
  long {X Y} := by
    constructor
    rintro p f hf
    obtain ⟨u,h,rfl⟩ := hf.rat
    simp only [obs_q L _ h, rank_lift, ← Point.obsRank_generic h, Bundle.obsRank]
    exact (tendsto_speed L p _).sub (tendsto_speed L p _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung
