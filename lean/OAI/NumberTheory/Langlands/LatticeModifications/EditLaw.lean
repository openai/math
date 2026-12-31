module

public import OAI.NumberTheory.Langlands.LatticeModifications.Edit
public import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetOrientation
public import OAI.NumberTheory.Langlands.LatticeModifications.TeichOrientation
public import OAI.NumberTheory.Langlands.AG.Op.Post

/-! # Edit chart compatibility and normalization -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p]
  [PerfectRing k p] (n : ℕ) (E : Type) [Finite E]

class JetDigitIso : Prop where
  isIso {l : ℕ} {T : Space k} {i o : T ⟶ latSpace p k n E}
    (P : isoBundle.Pen l i o) : IsIso P.chart

variable [ChowBM k] [Biv (Space k)] [Orientation k] [JetOrientation p k n E]

class JetDigitLaw : Prop where
  orient {l : ℕ} {T : Space k} {i o : T ⟶ latSpace p k n E}
    (P : isoBundle.Pen l i o) :
    ((teich.orient ..).base (prod.isPullback ..).flip).post P.chart P.chart_base =
      isoBundle.orient l i o

end OAI.NumberTheory.Langlands.LatticeModifications
