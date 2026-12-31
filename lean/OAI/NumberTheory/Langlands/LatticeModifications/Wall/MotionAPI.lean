module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Size
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Voltage
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.CrossNear
public import OAI.AlgebraicGeometry.Langlands.BerkMap

/-!
# The motion interface
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AlgebraicGeometry.Langlands

open Topology Scene
open scoped Berk

section

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C C' : Scene S F}
  {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]

/-- Agreement through `δ`, retaining actual agreement, voltages,
and any harbor bound. -/
structure Scene.Path.Shadows (x : C.Path A) (y : C'.Path A) (δ : ℝ) : Prop where
  agrees : x.tune.Agrees y.tune δ
  crossNear (z) : CrossNear (.const δ) (x.strings z) (y.strings z)
  voltage : x.voltage = y.voltage
  harbor {b N} : x.Harbor b N → y.Harbor b N

end

/-- Uniform motion estimates with loss at most `c` times the size of the reference. -/
structure MotionBounds {R : Roster} (S : Shape R) (c : ℝ) : Prop where
  pos : 0 < c
  solve {F : FieldOver R.toGround} {C C' : Scene S F} {Q : Osc F} {u : C.MerTune Q}
      {δ r} (hr : u.Size r) (hδ : r < δ) (ht : C.TagsNear C' (δ + c*r))
      {m : S.Matrices Q.WB} (hm : u.data.Agrees m (δ + c*r)) :
      ∃! v : C'.MerTune Q, u.Agrees v δ ∧ v.data = m
  shadow {F : FieldOver R.toGround} {C C' : Scene S F}
      {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
      [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
      {x : C.Path A} {u : C'.MerTune (F.perf A)}
      {δ r} (hr : x.tune.Size r) (hδ : 0 < δ) (hu : x.tune.Agrees u (δ + c*r)) :
      ∃ y : C'.Path A, x.Shadows y δ ∧ y.tune = u
  perturb {F : FieldOver R.toGround} {C C' : Scene S F}
      {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
      [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
      {x : C.Path A} {δ r} (hr : x.tune.Size r) (hδ : 0 < δ)
      (ht : C.TagsNear C' (δ + c*r))
      {z : A →ₐ[F.K] F.K} {w : C'.Strings}
      (hw : CrossNear (.const (δ + c*r)) (x.strings z) w) :
      ∃ y : C'.Path A, x.Shadows y δ ∧ y.strings z = w

class MotionAPI : Prop where
  bounds {R : Roster} (S : Shape R) : ∃ c, MotionBounds S c
  eventually_near {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}
      {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
      [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
      (x : C.Path A) (d : S.Depths) (z : A →ₐ[F.K] F.K) :
      ∀ᶠ z' in 𝓝 z, C.Near d (x.strings z) (x.strings z')
  perturb_flat {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C C' : Scene S F}
      {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
      [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
      (x : C.FlatArc A) {δ} (hδ : 0 < δ) (ht : C.TagsNear C' δ)
      {z : A →ₐ[F.K] F.K} {w : C'.Strings}
      (hw : CrossNear (.const δ) (x.strings z) w) :
      ∃ y : C'.FlatArc A, x.path.Shadows y.path δ ∧ y.strings z = w
  transfer {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C C' : Scene S F}
      {δ} (hδ : 0 < δ) (ht : C.TagsNear C' δ) (x : C.Strings) :
      ∃ y : C'.Strings, CrossNear (.const δ) x y

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
