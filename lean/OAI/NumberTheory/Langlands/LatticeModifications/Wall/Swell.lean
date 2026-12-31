module

import OAI.NumberTheory.Langlands.AG.Separated

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Backwash
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Gauge
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowBasis

/-! Line normalization for Reflux. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

lemma swell (R : Roster)
    [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)]
    [Brooke.Bay R] [Brooke.Gauge R] [R.Basis] [FlatAPI R.k] [ChartedAPI R.k] :
    Swell R where
  strong := (R.meadow_strong Unit).thenAs
    (BSmooth.iso R.lineMeadow.hom).strong (Subsingleton.elim ..)
  closed := by
    have := (Brooke.Bay.line (R := R)).qcSepScheme
    exact .of_comp (show ClosedImm (𝟙 _) from .of_isIso _) (QcSepScheme.sep R.line)
  eval := by
    intro _
    have h := Brooke.Gauge.cancel (R := R)
    unfold Op.chain at h
    replace h := congrArg (fun f => f.eval (ptClass R.k)) h
    rw [Op.thenAs_eval _ _ _ (.of_good _)] at h
    exact h.trans (Op.unit_eval _)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
