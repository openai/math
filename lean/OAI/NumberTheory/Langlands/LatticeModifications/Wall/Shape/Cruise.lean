module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.CoreCase
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Delivery
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.River.Snowpack

/-!
Cruising: singleton lease perfect-QP, dimension exactly expected when nonempty.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
variable {R : Roster} (S : Shape R)

class CruiseLaw : Prop where
  cruise {a t m : ℕ} {x : pt R.k ⟶ S.poles} (r : S.PortRange a t m)
    (hx : S.WithinCores x a) :
    PerfectQP (S.ship t m x) ∧ DimLE (S.ship t m x) (R.jetDimens m)

variable [S.CruiseLaw] [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [ChartDimAPI R.k] [S.River]

lemma cruise_lease {a t m l : ℕ} {x : pt R.k ⟶ S.poles} (r : S.PortRange a t m)
    (hx : S.WithinCores x a) (h : S.Fits m l) :
    PerfectQP (S.lease t h x) ∧ DimLE (S.lease t h x) (S.overhead l) := by
  have : NeZero l := ⟨by exact_mod_cast (h.pos.trans_le h.le).ne'⟩
  have b := River.bridge h
  have e := (S.board_isPullback t h x).flip
  obtain ⟨c,d⟩ := CruiseLaw.cruise r hx
  exact ⟨b.rep e c, ((b.base e).dim c.charted (by omega)).mpr d⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
