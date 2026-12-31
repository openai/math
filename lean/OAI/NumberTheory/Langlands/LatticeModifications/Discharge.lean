module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ribbon.Charge
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Market
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fan.Fan
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hrz
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Volume

/-! Discharge: horizontal charge leaving an exceptional coupon. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

open Wall

/-- Width of a horizontal direction used in the Segre expression. -/
def xi {R : Roster} (S : Shape R) (i : S.Panel) : S.Panel → ℝ := by
  classical
  exact S.signed (Pi.single i 1)

lemma signed_xi {R : Roster} (S : Shape R) (i : S.Panel) :
    S.signed (xi S i) i = 1 ∧
    ∀ j ≠ i, S.signed (xi S i) j = 0 := by
  classical
  simp [xi,Pi.single_apply]

end OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brocade

open Ribbon

variable {R : Roster} {S : Shape R}

def discharge (B : Brocade S) (f : Fan S)
    (x : S.Panel → ℝ) (z j : ℝ) : ℝ :=
  charge S.panelDim f.speed (fun i => (xi S i,0)) B.form (x,z) j

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brocade
