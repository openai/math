module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.RateAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.WingUp
public import OAI.NumberTheory.Langlands.Steam
import OAI.NumberTheory.Langlands.ClipMask
import OAI.NumberTheory.Langlands.Grove

/-! Assuming the basic existence of rates and sampler calibration,
obtain the full rate API. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open AG Space

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  [ChartDimAPI R.k] [ECyAPI R.k] [Cup.API R.k] [CycleAPI R.k] [FlatAPI R.k]
  [EulerAPI R.k] [CarrierAPI R.k] [RiseAPI R] [Reading.Steam R.k]
  [AngleLaw R] [Ground.Basis R.toGround] [ChowPointAPI R.k] [LocalDegreeAPI R.k]
  {S : Shape R} [S.Canvas] [S.CanopyAPI] [S.BedAPI] [S.ChangeLaw]

public lemma rateCombine
    (d : ∀ {D : Setting R} {O : Layer S} [NeZero O.level] (r : Reading D O), O.Valid →
      ∀ {ν}, D.Balanced ν → r.Rated ν (r.rate ν))
    (cal : ∀ {D : Setting R} {O : Layer S} [NeZero O.level] (r : Reading D O), O.Valid →
      ∀ {ν}, D.Balanced ν → ∀ {μ}, r.Rated ν μ → Sampling.RootRate r (D.weight ν) μ) :
    RateAPI S where
  rated := @d
  root r ho _ hν := cal r ho hν (d r ho hν)
  orchard r ho _ hν := (d r ho hν).orchardLaw ho
  raw r ho _ hν := (d r ho hν).raw ho
  rises := riseOp_forget
  rise ho hp _ hf _ hν := rise_rated (d _ ho hν) (d _ hp hν) ho hp hf
  mask r ho _ hν _ _ _ _ _ _ hx hy _ hu he hi _ hw :=
    (d r ho hν).mask ho hx hy hu ⟨he,hi,hw⟩
  probe r ho _ _ _ _ _ t z := Reading.probe_of ho (fun _ h => d r ho h) t z
  cup_label r ho _ hν _ _ _ _ _ _ _ hy u s U _ hv hst _ hw _ _ t z :=
    (d r ho hν).clip ho hy u s U hv hst hw t z

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
