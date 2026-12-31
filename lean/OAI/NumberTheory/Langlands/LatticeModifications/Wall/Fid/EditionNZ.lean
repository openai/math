module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.EditionValid
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.PlumbWing

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
open _root_.CategoryTheory AG Space Shape

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [Good (pt R.k)] [ChartChow R.k] [FlatCyclesAPI R.k]
  [Ground.Basis R.toGround]
  {S : Shape R}
  [AngleLaw R] [LocalDegreeAPI R.k] [ChowPointAPI R.k]
  [CarrierAPI R.k] [ChartDimAPI R.k] [S.BedAPI] [S.Canvas]
  [ChowModelAPI R.k]
  [ECyAPI R.k] [AffPosAPI R.k]

public lemma edition_valid : Cadastre.Valid (edition S) := by
  apply edition_valid_of
  intro l _ X f hx hi hp w x
  obtain ⟨z,e,_⟩ := (Stand.raw hx).wing_one hi x
  have q : S.wingNumber f z x = S.wingMoment f x z := by
    have t := (S.whirLaw l).chart w hp.chart z x
    rw [Category.id_comp] at t
    exact t
  exact ⟨z,by rw [← q,e]; simp⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
