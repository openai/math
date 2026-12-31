module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Crook.CrookWindow
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.DL

/-!
# Crook law on reed windows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

class Bend : Prop where
  law {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B}
    [T.Valid] [SecondCountableTopology T.K] {A : T.Atlas}
    (r : Reed A) [r.e.Valid] [r.d.Good] (z : T.Z) (d : ℝ) :
      Crook.Law (r.diag z d) d

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
