module
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import OAI.NumberTheory.Langlands.CatExact
import OAI.NumberTheory.Langlands.AF.ScalesBasic
public import OAI.NumberTheory.Langlands.Reservoir.River.Boat
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Liner.Bare.Glide
public import OAI.NumberTheory.Langlands.Reservoir.BasinTug
import OAI.NumberTheory.Langlands.LatticeModifications.Scan.ScanView

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir
open scoped Ac

open LatticeModifications PIT Filter DG _root_.CategoryTheory
namespace River.Boat

variable {I D ι : Type} [AddCommGroup D] {R : River I}
  {b : R.Boat} {F : Folio b.M D ι}
  [Serre.Available.{0}] [Brew] [Wires.ExtensionKit.{0, 0}]
  {w : Width} {l : F.Liner (R.eye F.U w)}

variable (n : l.Bare)
  (k : F.hedge.Oar) (x : F.seeds.Obj) [Rollout.Tools]

private def moor (p) (hx : F.roll.live x p) :
    (craft k x).Dock w (F.roll.post l.view.cat) p where
  mine := tug F.U R.P k.m (l.wire x p hx) w
  iso a := (n.glide x a p hx).cat
  fac X Y f := n.glide_load k.clear x X Y (k.move f) (k.secure f) p hx

include n in
lemma sail {C : TriCat.{0}} {y : F.seeds.Rep C} {s : Scan y F.roll} {hi}
    (h : s.Detects hi) :
    (craft k x).Launch w y := by
  have := l.view.faithful_cat.mpr n.scale.faithful_one
  exact Canoe.launch (h.send l.view.cat) ((h.live x).mono fun p hx => ⟨moor n k x p hx⟩)

end River.Boat
end OAI.NumberTheory.Langlands.Reservoir
