module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Spine
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.ParamCorrProof
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.GlobalLanglandsGroupTransferProof
import OAI.NumberTheory.Langlands.LocOps
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Bridge

/-! Final matching implications for the `Spine`. -/

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open _root_.NumberField _root_.Topology

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

variable [Stabilizers K] [FullLocal K] [FullLocalBasic K] [GenuineWeil K]
  [HasCoeff K] [Pu K] [RecMatch K]

variable {n : ℕ} [NeZero n]

omit [RecMatch K] in
private theorem arch (π : UCusp F n) (v : InfinitePlace F) :
    (coeff K ι π).toParam.locInf v = (π.loc (.infinite v)).archParam :=
  (Pu.ok ι).arch le_top π v (Prolong.std K ι v)

public theorem paramCorr [Corr K] : ParamCorr K := by
  apply paramCorr_of_cusp
  intro F _ _ ι n _ π
  ext1
  · change n = (coeff K ι π).toParam.dim
    simp [Corr.dim]
  · funext v
    exact (RecMatch.loc ι π v).symm
  · funext v
    exact (arch K ι π v).symm

variable [Corr K] [HasPicard K] [Picard K] [TwistCorr K]
variable (K' : Type) [Group K'] [TopologicalSpace K'] [GalCompact K']
  [Stabilizers K'] [FullLocal K'] [FullLocalBasic K'] [GenuineWeil K']
  [HasCoeff K'] [Pu K'] [RecMatch K']
  [Corr K'] [HasPicard K'] [Picard K'] [TwistCorr K']

public theorem transferOfMatch : Transfer K K' := by
  let := locCompatible K
  let := locCompatible K'
  apply transfer
  intro F _ _ ι ι' n _ σ
  constructor
  · funext v
    simp only [RealCusp.coeff, Param.locFin_twist, RecMatch.loc]
  · funext v
    simp only [RealCusp.coeff, Param.locInf_twist, arch]

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
