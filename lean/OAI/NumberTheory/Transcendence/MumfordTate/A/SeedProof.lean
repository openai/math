module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.AnchorSupply
public import OAI.NumberTheory.Transcendence.MumfordTate.A.Generator
public import OAI.NumberTheory.Transcendence.MumfordTate.A.GeoSub

/-! # Proof of geometric algorithm from period answers -/

public section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Effective

open Deep MumfordTate Groups
open scoped KZScope PeriodScope

variable [RealizationKit] (pp : PP) [SysFacts pp] [Anchor.Rich pp]

omit [Anchor.Rich pp] in
private theorem cell_geo {K : IntermediateField ℚ ℂ} [NumberField K]
    {k : Type} [Field k] [ERep k] {s : k →+* ℂ} (hs : LandsIn s K)
    {n : Type} [DecidableEq n] [Fintype n] [ERep n] {X : Sys K n}
    (h : Can (cellSeed pp s K X)) :
    Geometric pp K X := by
  simp only [cellSeed, can_eSome_iff, can_eBoth_iff, can_ensureE_iff] at h
  obtain ⟨_,_,f,_,_,rfl,_⟩ := h
  exact f.sys_geometric pp (nf_le_qbar K) hs

theorem geoSeed_geo {K : IntermediateField ℚ ℂ} [NumberField K]
    {n : Type} [DecidableEq n] [Fintype n] [ERep n] {X : Sys K n}
    (h : Can (geoSeed pp K X)) :
    Geometric pp K X := by
  obtain ⟨tag,h⟩ := can_eSome_iff.mp h
  have d := h.right
  split_ifs at d
  · exact cell_geo pp .rat d
  · exact cell_geo pp (fun x => x.property) d
  obtain ⟨e,rfl⟩ := (can_ensureE_iff.mp d).1
  exact (Anchor.Rich.closed.tens K).iso
    (Anchor.Rich.closed.base (geometric_tateSys pp) bot_le) (RSys.isomorphic_reindex _ e)

theorem geoSeed_generates [GeneratorInput] (K : IntermediateField ℚ ℂ) [NumberField K] :
    Geometric pp K = (admitsData (geoSeed pp) K).Generate := by
  apply le_antisymm
  · refine RSys.Pred.generate_le ?_ (RSys.Pred.tensorClosed_generate _)
    rintro n _ _ _ ⟨A,i,f,rfl⟩
    apply RSys.Pred.le_generate
    obtain ⟨_,hn⟩ := exists_rep_finData n
    obtain ⟨_,hA⟩ := GeneratorInput.cell _ GeneratorInput.rat A
    refine ⟨inferInstance, hn, can_eSome_iff.mpr ⟨0,?_⟩⟩
    simp only [can_eBoth_iff, ↓reduceIte, cellSeed, can_eSome_iff, can_ensureE_iff]
    exact ⟨Can.of_enumerate (by eff) _, displayCell A, i, f, hA,
      Can.of_enumerate (by eff) _, rfl, GeneratorInput.frames _ GeneratorInput.rat _ hA _ _ hn f⟩
  · refine RSys.Pred.generate_le ?_ (Anchor.Rich.closed.tens K)
    rintro _ _ _ _ ⟨_,_,h⟩
    exact geoSeed_geo pp h

variable [EDR] [BettiBasisAPI] [Anchor.Toolkit]

omit [RealizationKit] [SysFacts pp] [Anchor.Rich pp] in
lemma cellSeed_P : Can (
    ALL (k : Type) [Field k] [ERep k] (s : k →+* ℂ), cellBaseData s ⟶ₑ
      ALL K, EIX n, ALL X : Sys K n, cellSeed pp s K X ⟶ₑ getE X.P) := by
  eff_intro' k s K n X +d
  eff_obtain A i f (h) := d
  eff_have : getE f
  · eff_apply FramesEff.read
    all_goals eff
  rw [(can_ensureE_iff.mp h.can.right.right).1]
  eff_change getE f.period
  eff

variable [GeneratorInput]

theorem geoSeed_reduction : SysReduction (geoSeed pp) (sysPeriodData (Geometric pp)) := by
  eff_intro' K n X +_ +_ +d
  eff_split
  · eff_change getE X.P.val
    eff_obtain tag (h) := d
    eff_cases ht : tag = 0
    · eff
    · rw [ite_eq_left ht] at h
      eff_have := (cellSeed_P pp) ℚ (algebraMap ℚ ℂ) K n X
      · eff_apply GeneratorInput.rat
      · eff
      · eff_apply h eff_snd eff_stop
      eff
    rw [ite_eq_right ht] at h
    eff_cases ht' : tag = 1
    · eff
    · rw [ite_eq_left ht'] at h
      eff_have := (cellSeed_P pp) K (algebraMap K ℂ) K n X
      · eff_apply GeneratorInput.base; eff
      · eff
      · eff_apply h eff_snd eff_stop
      eff
    rw [ite_eq_right ht'] at h
    obtain ⟨e,hX⟩ := (can_ensureE_iff.mp h.can.right).1
    rw [hX]
    eff_intro i j
    eff_change getE (tateSys.P.val () ())
    eff
  · exact geoSeed_geo pp d.can

theorem geometric_of_answers
    (ha : SysReduction (sysPeriodData (Geometric pp)) geoAnswers)
    (hc : GeoCapture (Geometric pp)) : GeometricAlgorithm pp := by
  obtain ⟨alg,per⟩ := geo_algorithm_of_period (geoSeed_generates pp)
    (geoSeed_reduction pp) ha (by eff) (fun _ => GeneratorInput.numberField _)
  exact ⟨alg,per,hc⟩

end OAI.NumberTheory.Transcendence.Effective
