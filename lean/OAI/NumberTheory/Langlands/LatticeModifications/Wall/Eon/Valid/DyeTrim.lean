module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ReelTrim
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.EAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Palm

/-!
# Legend on nodes, with powers
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid

open Set _root_.CategoryTheory AG Space Mint

variable {R : Roster} [ReelBase R] {S : Shape R} {q : Eon} {a : ℕ} {Y : Node R.k}
  (h : q.Valid S a) (i : R.I)

lemma ground_trim (g : Y.Map (h.node i Unit)) :
    Y.gd.Steady (h.ground i g ≫ S.trimmings h.fits) :=
  (Shape.trimmings_steady h.fits).pre (h.grounded i g)

variable [ChowBM R.k] [Biv (Space R.k)] [ReelLegend R] [Orientation R.k]
  [BMLaws (Space R.k)] [CycleAPI R.k] [ReelTrim R] [Zariski S.auxiliary]

lemma legend_trim (g : Y.Map (h.node i Unit))
    {f} (hf : Y.gd.Steady f) (eqn : h.ground i g ≫ S.trimmings h.fits = f)
    (e : (S.profile i).Aux → ℕ) (x : S.Scroll i a) :
    g.pull (h.legend i e x) =
      EO.tint Y.support hf (S.trimPower i e) (g.pull (h.legend i 0 x)) := by
  rw [h.legend_power]
  exact EO.pullLE_tint (h.node i Unit).support (h.decoration_steady i) g.map eqn Y.support hf g.sub _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid
