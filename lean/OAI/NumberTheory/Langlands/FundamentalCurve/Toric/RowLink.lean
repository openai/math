module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Press
public import OAI.NumberTheory.Langlands.ArithRows

/-!
# Row iso to link
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link
open scoped Ac Reg

variable {R : Arith} {X Y Z W : Reg R}

abbrev Reg.row (X : Reg R) := X.b.row X.pos

def rowLink (X Y : Reg R) (e : X.row.Iso Y.row) : Link X Y :=
  ⟨e.bdlGen, ⟨_, rfl⟩, _, rfl⟩

lemma rowLink_trans (e : X.row.Iso Y.row) (f : Y.row.Iso Z.row) :
    rowLink X Z (e.trans f) = rowLink X Y e ≫ᵢ rowLink Y Z f :=
  Link.ext (IsoA.ext (R.gen.map_seq e.hom f.hom))

lemma rowLink_refl : rowLink X X (.refl _) = refl X :=
  Link.ext (IsoA.ext (R.gen.map_aid _))

variable [NeutralTensor R]

lemma rowLink_mul (e : X.row.Iso Y.row) (f : Z.row.Iso W.row) :
    rowLink (X ⊗ᵣ Z) (Y ⊗ᵣ W) (e.mul f) = rowLink X Y e ⊗ᵢ rowLink Z W f :=
  Link.ext (IsoA.ext (X.b.map_tensor ..))

lemma rowLink_assoc :
    rowLink ((X ⊗ᵣ Y) ⊗ᵣ Z) (X ⊗ᵣ Y ⊗ᵣ Z) (.mulAssoc X.row Y.row Z.row) =
      assoc X Y Z :=
  Link.ext (IsoA.ext (X.b.map_tAssoc_hom ..))

lemma rowLink_braid :
    rowLink (X ⊗ᵣ Y) (Y ⊗ᵣ X) (.mulComm X.row Y.row) =
      braid X Y :=
  Link.ext (IsoA.ext (X.b.map_tBraid_hom ..))

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
