module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Market
public import OAI.NumberTheory.Langlands.LatticeModifications.Regalia.Regalia
public import OAI.NumberTheory.Langlands.AG.Quiet

/-!
# Earn frame: special-fiber maps to two displays along inset supports

A hypothesis in the marker formulas.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R}

namespace Farm
variable {O : Layer S} (M : Farm O)

/-- Along support of one fee, there is an invariant map to a scheme
identifying a set of lines with given classes on the special fiber. -/
def Sights (e : VDivR M.param) {D : Space R.k} {β : Type}
    (L : β → QC.Line D) (pay : β → EPicR M.special.gd) : Prop :=
  let u := M.special.gd.restrictMap (M.special.space.red (M.supp e)).ι
  ∃ f, ∃ g : GD.Map (M.special.gd.restrict (M.special.space.red (M.supp e)).ι)
      (GD.discrete D) f,
    ∀ j, EPicR.cls ((L j).quiet.pull g) = EPicR.pull u (pay j)

def panelPay (j : S.Panel) := M.hrz (Regalia.kronecker j)

end Farm

namespace Brocade

/-- The frame hypothesis for Earn, given schemes D (marker) and E
(graph blowup), with P the horizontal lines on D and Q the horizontal
plus order (none, *negative* hyperplane) lines on E. No coherence
between panels or with frames on other rigs required. -/
def Renders (marked bare : Brocade S) (A : Ordnance S)
    (c : marked.Seal A.D) (c₀ : bare.Seal A.D) (n : ℕ+)
    {D E : Space R.k}
    (P : S.Panel → QC.Line D) (Q : Option S.Panel → QC.Line E) : Prop :=
  ∀ U, A.D.Coin U → ∃ X : A.Rig, ∃ v w,
    marked.Prices c n U X v ∧ bare.Prices c₀ n U X (v+w) ∧ VDivR.Eff w ∧
    X.farm.Sights v P X.farm.panelPay ∧
    X.farm.Sights w Q (fun | some j => X.farm.panelPay j | none => X.farm.cl v)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brocade
