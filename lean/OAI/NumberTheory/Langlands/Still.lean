module
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.Length.LengthBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
import OAI.NumberTheory.Langlands.AF.ScalesBasic
public import OAI.NumberTheory.Langlands.Ribbon.Arith
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat
public import OAI.NumberTheory.Langlands.FullSub.FullRestrict

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Ribbon
open scoped Ac

universe u v

variable {C : Ac.{u}} [Tensor C] (J : Ribbon C)
  {P : FullSub C} [P.MulClosed] [P.UnitClosed]

def under (h : ∀ x, P.mem (J.obj x)) : Ribbon P.cat where
  obj x := ⟨J.obj x, h x⟩
  mul x y :=
    ⟨(J.mul x y).hom, (J.mul x y).inv, (J.mul x y).hom_inv, (J.mul x y).inv_hom⟩
  unit := ⟨J.unit.hom, J.unit.inv, J.unit.hom_inv, J.unit.inv_hom⟩
  change := J.change
  change_self := J.change_self
  change_ne := J.change_ne
  assoc := J.assoc
  braid := J.braid
  lunit := J.lunit
  runit := J.runit

lemma push_under {D : Ac.{v}} [Tensor D] (h : ∀ x, P.mem (J.obj x)) (G : TFun C D) :
    (J.under h).push (P.restrictT G) = J.push G := rfl

lemma self_push : J.push (TFun.id C) = J := by
  cases J
  unfold push
  congr 1
  · funext x y
    exact IsoA.ext (Mor.aid_seq _)
  · exact IsoA.ext (Mor.aid_seq _)

open ArithmeticIntersections Arith

variable {R : Arith} [NeutralTensor R] {J : Ribbon R.B}

def Valid.still (v : J.Valid) : Ribbon R.N := J.under v.neutral

lemma Valid.still_length (v : J.Valid) (x) : len R.N (v.still.obj x) = Real.exp (-x) :=
  v.rank x

lemma Valid.push_still (v : J.Valid) {S : Arith} (G : TFun R.B S.B) :
    v.still.push (R.nSub.restrictT G) = J.push G := rfl

end OAI.NumberTheory.Langlands.Ribbon

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
open scoped Ac
open Arith

variable {A B : Arith} {G : TFun A.B B.B}

structure Gentle (G : TFun A.B B.B) : Prop where
  rk {X Y} (f : Mor X Y) :
    (len B.G).rk (B.genT.map (G.map f)) = (len A.G).rk (A.genT.map f)
  neutral (X : A.Bundle) : X.Neutral → (G X).Neutral

lemma Gentle.id (A : Arith) : Gentle (TFun.id A.B) where
  rk _ := rfl
  neutral _ h := h

lemma Gentle.rank (h : Gentle G) (X : A.Bundle) : (G X).rank = X.rank := by
  have e := h.rk (aid X.inB)
  rw [AF.map_aid, AF.map_aid, AF.map_aid, Length.rk_aid, Length.rk_aid] at e
  exact e

lemma Gentle.neutral_rk {X Y : A.N} (h : Gentle G) (f : Mor X Y) :
    (len B.G).rk (B.genT.map (G.map (A.nIncl.map f))) = (len A.N).rk f := by
  have s : A.nGen.Scales 1 := ⟨A.exact_nGen, fun _ => (one_mul _).symm, zero_le_one⟩
  exact (h.rk _).trans (s.rk_eq f)

lemma gentle_map (m : TMap A B)
    (hr : ∀ X, B.rank (m.g X) = A.rank X)
    (hn : ∀ X : A.Bundle, X.Neutral → (m.bundle X).Neutral) :
    Gentle m.bundleT where
  neutral := hn
  rk {X Y} f := by
    have s : m.g.Scales 1 := ⟨m.exactG, fun x => (hr x).trans (one_mul _).symm, zero_le_one⟩
    exact (congrArg (len _).rk (m.bundle_map X Y f)).trans (s.rk_eq _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
