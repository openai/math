module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Gear
import OAI.NumberTheory.Langlands.ChartTransport

/-!
# Flatness through tensor functor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dust.Chart

open scoped Ac


open TFun

variable {K N P : Ac.{0}} [Tensor K] [Tensor N] [Tensor P]
  {H : TFun K N} {m : Mill K Badge} {B : Badges} (g : Chart m H) (F : TFun N P)

private theorem arrow_match {X Y Z : N} {Z' : P} {p : Mor X Z} {q : Mor Y Z}
    (e : ArrowEq p q) {s : Mor (F Z) Z'}
    {p' : Mor (F X) Z'} {q' : Mor (F Y) Z'}
    (a : F.Matches (aid _) s p p') (b : F.Matches (aid _) s q q') :
    ArrowEq p' q' := by
  cases e.src
  cases e.eq
  exact .ofEq (by simpa using a.eq.symm.trans b.eq)

theorem flat_through (h : g.weave.Flat B) : (g.map F).weave.Flat B := by
  let t := Transport.map g F
  intro A a i
  exact arrow_match F (h A a i) (t.weave.coord _ _)
    ((Matches.runit F (t.obj A)).inv.seq (t.mill.carrier.unit.wl (t.obj A)))

theorem proj_col_map (c : Cell Badge) :
    F.map (g.col c).proj = ((g.map F).col c).proj := by
  have h := ((Transport.map g F).col c).proj.eq
  change _ ≫ₐ aid _ = aid _ ≫ₐ _ at h
  simpa using h

end OAI.NumberTheory.Langlands.LatticeModifications.Dust.Chart
