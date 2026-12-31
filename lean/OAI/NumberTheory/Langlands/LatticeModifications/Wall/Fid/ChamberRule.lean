module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Track
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Calibrate

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
open _root_.CategoryTheory AG Space Shape

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [Good (pt R.k)] [ChartChow R.k]

variable [ChartDimAPI R.k] [ECyAPI R.k] [EtaleModelAPI R.k] [QPFlatAPI R.k]
  [ChartPullFlat R.k] [AngleLaw R] [LocalDegreeAPI R.k] [FlatCyclesAPI R.k]
  [ChowPointAPI R.k] [CarrierAPI R.k]
  [Ground.Basis R.toGround] [Brooke.Sound R] [MeadowQP R.toGround]

  [ChowModelAPI R.k] [AffPosAPI R.k] {S : Shape R} [S.WhirAPI] [S.BedAPI]

public lemma chamberRule : ChamberRule S := by
  rintro l _ X f h hir P hp U _ u hu y ⟨b,hb⟩
  obtain ⟨w,hw⟩ := wheel_recover P hp hb
  refine ⟨w.chamber h.charted hu (loft_small R S l).1 hw, ?_⟩
  obtain ⟨c,hc,k⟩ := h.wing_one hir (u.app y)
  rw [(S.whirLaw l).chart h.whir hu c y] at hc
  intro t z q
  have := t.good
  obtain ⟨⟨ht,a⟩,ξ,hξ⟩ := w.hits_one h.charted h.dim hu hw t c ((h.whir.chart hu).iso y) hc
  simp only [one_smul] at a
  constructor
  · rintro ⟨-,e⟩
    have v := e ξ
    conv_lhs at v => rw [(k z).1,map_smul,map_smul]
    rw [← a ξ,hξ] at v
    exact smul_left_injective ℚ ptClass_ne_zero v.symm
  · rintro rfl
    refine ⟨ht,fun β => ?_⟩
    conv_lhs => rw [(k z).1,map_smul,map_smul,a]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
