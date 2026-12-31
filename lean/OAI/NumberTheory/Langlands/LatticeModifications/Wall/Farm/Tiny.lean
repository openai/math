module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Transplant
public import OAI.NumberTheory.Langlands.AG.EStamp
public import OAI.NumberTheory.Langlands.AG.QIdeal.Zeros
public import OAI.NumberTheory.Langlands.AG.WeakCone

/-!
# Tiny fee on a refinement
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm
open AG _root_.CategoryTheory Space

variable {R : Roster} {S T : Shape R} {O : Layer S} {L : Layer T}
  {M : Farm O} {N : Farm L}

def Level (M : Farm O) (J : QIdeal M.special.space) : Prop :=
  J.FG ∧ M.special.gd.KeepsIdeal J

namespace Transplant

/-- Claim a vertical fee principalizing a given special ideal.
The fee corresponds to a divisor with section on the new special fiber.
Remark: this section must generate the ideal even on components where
it becomes a zero divisor. -/
structure Claims (f : M.Transplant N) (J : QIdeal M.special.space)
    (d : VDivR N.param) : Prop where
  eff : VDivR.Eff d
  supp : N.supp d = ptMap f.sp ⁻¹' Set.range (ptMap J.zeros.ι)
  stamp : ∃ s : EStamp N.special.gd, s.stamp.ideal = J.pull f.sp ∧
    EPicR.cls s.L = -N.cl d

def Virtue (f : M.Transplant N) (d : VDivR N.param) : Prop :=
  ∀ ⦃w⦄, w ∈ M.special.gd.positive →
    ∃ ε : ℝ, 0 < ε ∧ EPicR.pull f.map w - ε • N.cl d ∈ N.special.gd.positive

/-- Resolve the minimum of two fees, with disjoint tails. -/
def Splits (f : M.Transplant N) (d e : VDivR M.param) : Prop :=
  ∃ c l r, VDivR.Eff c ∧ VDivR.Eff l ∧ VDivR.Eff r ∧
    f.fee d = c + l ∧ f.fee e = c + r ∧ Disjoint (N.supp l) (N.supp r)

end Transplant
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm
