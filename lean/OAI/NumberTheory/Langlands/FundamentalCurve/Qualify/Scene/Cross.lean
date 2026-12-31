module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Jet
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Fold
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Pad.Wire

/-!
# Unpacking crossings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


private theorem unpack_cross {R : Arith} {E D : R.Bundle} (p : Pad E D)
    {v : R.Place} (sp : Specialization v) [sp.Good] (x y)
    (U V : R.Bundle) (f : Mor (v.reduce x y U.obj) (v.reduce x y V.obj)) (X Y)
    (h : (D.obj ◁ₐ f).push (sp.spTensor x y D U X) = sp.spTensor x y D V Y) :
    (p.carrier.obj ◁ₐ foldMap E.obj f).push
      (sp.spTensor x y p.carrier (E.tensor U) ((p.extend U).unpack X)) =
        sp.spTensor x y p.carrier (E.tensor V) ((p.extend V).unpack Y) := by
  have e : (foldMap D.obj f).push (sp.sp x y (D.tensor U) X) =
      sp.sp x y (D.tensor V) Y := (fold_iff ..).mp h
  suffices (foldMap p.carrier.obj (foldMap E.obj f)).push
      (sp.sp x y ((p.extend U).carrier.tensor (E.tensor U)) ((p.extend U).unpack X)) =
      sp.sp x y ((p.extend V).carrier.tensor (E.tensor V)) ((p.extend V).unpack Y) from
    (fold_iff ..).mpr this
  rw [Pad.spec_unpack, Pad.spec_unpack]
  erw [← Mor.seq_push, ← fold_extend, Mor.seq_push, e]
  rfl

variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {D : R.wires.SubRightAct (TimeGroup G)}
variable {C : R.N} {L : ℝ} {t : Tape P L} {v : Sight P D}

variable (s : Scene t C v)

theorem exhibit_cross (W) {A Y} (h : Member D A Y)
    {p j I J x y} (hp : p ∈ t.uses) (cr : Cross p j I J x y) (w) :
    ∀ᶠ i in s.F,
      let U := amp t W C
      let img (I : Box L) := (P.spec p).spTensor x y (R.ofN A) (U.S I w)
        (s.exhibit W (I,w) i Y)
      ((R.ofN A).obj ◁ₐ U.cross p I J w x y).push (img I) = img J := by
  have := s.valid.places.spec hp
  let q := (Pad.left A W).extend (R.ofN C)
  let X i (I : Box L) := (s.j i).jet (I,w) ((Pad.right A W).pad Y : NC (A ⊗ₒ W))
  filter_upwards [s.cross w ((Pad.right A W).member h) hp cr] with i e
  exact unpack_cross q _ x y (t.S I w) (t.S J w) (t.cross p I J w x y) (X i I) (X i J) e

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene
