module
public import OAI.NumberTheory.ShaFiniteness.Bundle.Build.Basic

/-!
# Native label criterion

Auxiliary Kit structure just on the native labels of a weak curve.
We will prove it implies Sound, in particular for lattice modifications.

-/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj Tower
namespace WC

variable {V : Type} {wt : V → ℝ}


structure Anchor (W : WC wt) where
  Arrow {F G} : W.Label F → W.Label G → (F.obj ⟶ₒ G.obj) →
    (∀ v, F.loc v ⟶ₜ G.loc v) → Prop

namespace Anchor
variable {W : WC wt} (R : Anchor W)

@[implicit_reducible]
def kit : Kit wt where
  pos := W.pos
  C := W.C
  H := W.H
  motion := W.motion
  unit := W.unit
  cFull := W.cFull
  cBounded := W.cBounded
  hFull := W.hFull
  hBounded := W.hBounded
  Label := W.Label
  d := W.d
  prod := W.prodLabel
  Arrow := R.Arrow

class Law : Prop where
  core : R.kit.Law
  d_sub {F} (a : W.Label F) (U h X) :
    W.d (W.subLabel a U h) X = W.d a (U.incl.map X)
  d_quot {F} (a : W.Label F) (U h X) :
    W.d (W.quotLabel a U h) X + W.d a U = W.d a (U.proj.comap X)
  incl {F} (a : W.Label F) (U h) :
    R.Arrow (W.subLabel a U h) a U.incl (fun v => (F.red v U).incl)
  proj {F} (a : W.Label F) (U h) :
    R.Arrow a (W.quotLabel a U h) U.proj (fun v => (F.red v U).proj)
  eval {ι : Type} [Finite ι] {F : ι → W.Face} (a : ∀ i, W.Label (F i)) (i) :
    R.Arrow (W.piLabel a).label (a i) (Obj.eval (fun j => (F j).obj) i)
      (fun v => Tower.eval (fun j => (F j).loc v) i)
  single {ι : Type} [Finite ι] [DecidableEq ι] {F : ι → W.Face} (a : ∀ i, W.Label (F i)) (i) :
    R.Arrow (a i) (W.piLabel a).label (Obj.single (fun j => (F j).obj) i)
      (fun v => Tower.single (fun j => (F j).loc v) i)
  transport {F G} (a : W.Label F) (e : F.Iso G) :
    ∃ b : W.Label G, R.Arrow a b e.cold.hom (fun v => (e.hot v).hom) ∧
      R.Arrow b a e.cold.symm.hom (fun v => (e.hot v).symm.hom)

attribute [instance] Law.core

/-- Structural arrows valid also at modified lattices. -/
structure Wire (A B : W.Bundle) (f : A.obj ⟶ₒ B.obj)
    (g : ∀ v, A.loc v ⟶ₜ B.loc v) : Prop where
  arrow : R.kit.Arrow A.coat.label B.coat.label f g
  sends (v) : (g v).Sends (A.base v) (B.base v)

end Anchor
end WC

end OAI.NumberTheory.ShaFiniteness
