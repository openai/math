module

public import OAI.NumberTheory.Langlands.AF.Scales.ScalesScore
public import OAI.NumberTheory.Langlands.IsoA.MapFlag
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured

/-!
# Trace of arithmetic in a generic tensor category
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec

open scoped Ac

structure Trace (C E : Ac) [Tensor C] [Abel C] [Measured C]
    [Tensor E] [Abel E] [Measured E] where
  path : TFun C E
  scales : path.toAF.Scales 1

namespace Trace

variable {C E : Ac} [Tensor C] [Abel C] [Measured C]
  [Tensor E] [Abel E] [Measured E] (T : Trace C E)
  {X Y : C} {B D : E}

def point (i : IsoA (T.path X) B) : RankHom (Sb X) (Sb B) :=
  i.rankHom.comp (T.scales.rankHom X)

theorem point_apply (i : IsoA (T.path X) B) (x : Sb X) :
    T.point i x = i.sub (T.path.toAF.sub x) := rfl

def tensor (i : IsoA (T.path X) B) (j : IsoA (T.path Y) D) :
    IsoA (T.path (X ⊗ₒ Y)) (B ⊗ₒ D) :=
  (T.path.mul X Y).symm.trans (i.tensor j)

end Trace

open ArithmeticIntersections

variable {S : Arith} {E : Ac} [Tensor E] [Abel E] [Measured E]
    (T : Trace S.G E)

abbrev Trace.Place (X : S.B) (B : E) := IsoA (T.path (S.gen X)) B


variable {X Y : S.B} {B D : E}

def Trace.pair (i : T.Place X B) (j : T.Place Y D) : T.Place (X ⊗ₒ Y) (B ⊗ₒ D) :=
  T.tensor i j

def Trace.pre (i : T.Place X B) (e : IsoA Y X) : T.Place Y B :=
  (T.path.toAF.iso (S.gen.iso e)).trans i

end OAI.NumberTheory.Langlands.FundamentalCurve.Spec
