module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.TightDepth
import OAI.NumberTheory.Langlands.FundamentalCurve.TightOrigin
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.TapeAct

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open ArithmeticIntersections Arith _root_.Filter
variable [HaveCompactArc] [WindowCore] [HaveCanSpec] [ChamberGrade] [HaveMixed] [HaveTapeDepth]

namespace Tower.Level.IsTape
variable {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B}
  [T.Valid] [SecondCountableTopology T.K] {L : T.Level}
  {r : ℝ} {t : Tape B.P r} {l : t.Label L.K}

private theorem package (hl : L.IsTape l) : hl.TightLaws where
  generic hq := (hl.skid_id hq).projected
  residue hq χ hv := (hl.skid_residue hq χ hv).projected
  eval hq _ hv e d := (hl.skid_eval hq hv e d).projected
  depth hq _ := hl.depth hq
  origin hq _ hp hne _ hχ _ := hl.origin hq hp hne hχ
  mass f := hl.ledgerOK.mass _
  act_kernel _ := hl.kernel_action _ _
  act_jet hf z _ := hl.jet_action hf z
  dist_jet hf _ := (hl.holds_page _).dist_le hf
  dense X := by
    intro x
    obtain ⟨y,hy,h⟩ := hl.ledgerOK.dense x
    exact mem_closure_of_tendsto hy (Eventually.of_forall fun n =>
      (h n).imp fun _ hk => ⟨(hl.lower_code hk).2, hk⟩)

end Tower.Level.IsTape

public theorem HaveTight.make : HaveTight where
  tightLaws := Tower.Level.IsTape.package

end OAI.NumberTheory.Langlands.FundamentalCurve
