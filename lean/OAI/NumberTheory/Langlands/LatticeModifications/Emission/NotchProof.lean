module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Notch
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Suspend
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Gauge.Good.Ready
import OAI.NumberTheory.Langlands.LatticeModifications.Tuck

/-!
# Proof of the slit criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open _root_.CategoryTheory DG
open scoped Ac

private lemma place [CanvasLaw] {ι : Type} {V : Studio ι} {L : Lab ι} {c : Seal.Mode}
    {i : V.seed.Obj} {a : PairYears.Endo V.heart.C} {Y : ((V.stage L).sec c).C.Obj}
    {p : V.seed.edge i i} {q : ((V.stage L).gen c).obj i ⟶ Y}
    {b} (v : V.Valid L b)
    (u : TriCat.Cuff (C := ((V.stage L).sec c).C.triCat) (((V.stage L).gen c).map p) q)
    (k : ∀ t, ExactA (a.app _) (V.roll.stroke p t)) : Notch V L c a i Y := by
  obtain ⟨d, e⟩ := u
  have e' := e
  obtain ⟨r,_,_,_,sx,sy,_,hr⟩ := e
  refine ⟨Sweep.sill_of_period sx.ext sy.ext, r, fun t live D tails => ?_⟩
  let g : V.Gauge L c V.heart := ⟨AF.id _, D⟩
  have y : g.Good := ⟨tails, AF.scales_id _⟩
  exact (y.ready v).tuck e' hr t live a (k t)

lemma notchBuild [DayLaw] [CastLaw] [CanvasLaw] [SpanLaw] [WireLaw] : NotchLaw where
  slot h f k c i := by
    obtain ⟨_, _, u, e⟩ := f.suspend (c := c) h k i
    exact place k.wide.choose_spec.prod.valid u e

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
