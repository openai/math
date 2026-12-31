module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.Pocket
public import OAI.NumberTheory.Langlands.LatticeModifications.Residual
public import OAI.NumberTheory.Langlands.AG.Cup.API

/-!
# Global and local vertical charge
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lintel

open AG Space _root_.CategoryTheory Wall

variable {R : Roster} {S : Shape R} {O : Layer S} {M : Farm O}

/-- Farm lies above the screen and special fibre is not too large. -/
structure LiesOver (M : Farm O) (f : M.space ⟶ O.space) (m : ℤ) : Prop where
  layer : O.Valid
  charted : Charted M.space
  proper : PQPProper f
  time : f ≫ O.t = M.t
  special : IsPullback M.spIncl M.special.map f O.spIncl
  dim : DimLE M.special.space m

def Vertical (D : Cup.Stroke M.gd) : Prop :=
  D.zeros ⊆ Set.range (ptMap M.spIncl)

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k]

/-- Charge over special fibre. -/
def bounty (μ : Cup.Degree O.spAct.gd (S.overhead O.level))
    (M : Farm O) (m : ℤ) {n} (θ : ECy M.space n) (D : Cup.Stroke M.gd)
    (ls : List M.special.gd.lineR) : ℝ :=
  μ.cup.app M.special.gd M.special.map ls (ECy.cap (eulerAt D.s M.spIncl) m θ)

variable [ChernAPI R.k] [NeZero O.level] {x : S.atlas O.level (baseAlg R.k)}

/-- A through-site charge obtained on a wing cut.
No independence of choices required. -/
def Receipt (M : Farm O) (f : M.space ⟶ O.space) {n} (θ : ECy M.space n)
    (D : Cup.Stroke M.gd) (ls : List M.special.gd.lineR)
    (y : O.space (baseAlg R.k)) (c : Comb x) (q : ℝ) : Prop :=
  ∃ (p : Pocket O c) (B : Booth M p), p.Fit y ∧
    B.Short ls.length ∧ B.Localized D ∧
    ∃ (h : B.Fit f) (_ : Good B.U) (_ : Good B.P) (_ : Good B.F),
      B.charge D ls (h.slice θ) = q

end OAI.NumberTheory.Langlands.LatticeModifications.Lintel
