module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mirror.Mirror
public import OAI.CategoryTheory.Langlands.PrefArrow
public import OAI.NumberTheory.Langlands.TensorSbBasic
public import OAI.NumberTheory.Langlands.TensorOp
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.ShapeBatch

/-!
# Duality for a gear

An ambient wire has a bundle dual. On the current window this gives
a gap-preserving identification of the cut spaces, intertwining tensor
rectangle tests.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tone

open CategoryTheory.Langlands
open Filter Mirror
open scoped Ac ENNReal


structure Clef (g : Gear) (C : Ac.{0}) [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C] where
  J : TFun g.N.op (FB C)
  ramp X : g.c.Cut X ≃o (Sb (win g.c.W (J X.op)))ᵒᵈ
  cost {X} (a b : g.c.Cut X) : gap (ramp X b).ofDual (ramp X a).ofDual = gap a b
  back {X} (t) (a : g.c.Cut X) :
    (ramp X ((tau t _).pull a)).ofDual = (tau t _).push (ramp X a).ofDual
  spectator {X} (a : g.c.Cut X) (D : g.N) :
    (ramp _ (g.c.wr a D)).ofDual =
      ((win g.c.W).map (J.mul X.op D.op).hom).push
        ((ramp X a).ofDual.tensor (⊤ : Sb (win g.c.W (J D.op))))
  leads {X Y Z : g.N} (f : Mor (X ⊗ₒ Y) Z) (a b c) :
    g.c.Leads (g.g.rect a b) f c ↔
      (prefArrow g.c.W (J.map f.op ≫ₐ (J.mul X.op Y.op).inv)).staram.rel
        (ramp X a) (ramp Y b) (ramp Z c)

variable {g : Gear} {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C] (k : Clef g C)

/-- Compare a wire with an amplified bundle. -/
structure Tuner (B : g.N) (X : FB C) where
  pad : FB C
  pos : 0 < len C (win 1 pad)
  e : IsoA (k.J B.op) (X ⊗ₒ pad)


namespace Tuner

variable {k} {B D E : g.N} {X Y Z : FB C} (x : Tuner k B X) (y : Tuner k D Y) (z : Tuner k E Z)

/-- The stamp on the gear window. -/
def sp (a : Sb (win g.c.W X)) : g.c.Cut B :=
  (k.ramp B).symm (((win g.c.W).map x.e.inv).push (a.tensor (⊤ : Sb (win g.c.W x.pad))))

/-- Matching amplified split with a test on wires. -/
def Matches (f : Mor (B ⊗ₒ D) E) (δ : Mor Z (X ⊗ₒ Y)) (φ : IsoA z.pad (x.pad ⊗ₒ y.pad)) : Prop :=
  k.J.map f.op ≫ₐ (k.J.mul B.op D.op).inv =
    z.e.hom ≫ₐ (δ ⊗ₐ φ.hom) ≫ₐ (tInterchange ..).hom ≫ₐ x.e.inv ⊗ₐ y.e.inv

end Tuner

end OAI.NumberTheory.Langlands.LatticeModifications.Tone
