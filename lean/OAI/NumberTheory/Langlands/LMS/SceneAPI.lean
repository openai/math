module

public import OAI.NumberTheory.Langlands.Rows.View
public import OAI.NumberTheory.Langlands.LMS.StableDefs
public import OAI.NumberTheory.Langlands.LMS.GradingDefs
public import OAI.NumberTheory.Langlands.Arrows.Scene

/-!
# Scene bridge

A local metric system viewed at a single grade gives a BT scene.
Units: total (multiply rank and squared distance by dimension).
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LMS
open Arrows

variable {C : Ac.{0}} [Tensor C] [Rows C] {D : Ac.{0}}

structure SceneBridge (S : LMS C) (v : Rows.View C D) (T : Scene D) where
  pack {X A} (i : v.Frame X A) : S A ≃o T.P X
  cone : S.Cone → T.IsCone
  mass {X A} (i : v.Frame X A) : BT.mass (T.P X) = A.dim
  rk_pack {X A} (i : v.Frame X A) (x) : rk (pack i x) = A.dim * rk x
  dist_pack_sq {X A} (i : v.Frame X A) (x y) :
    dist (pack i x) (pack i y) ^ 2 = A.dim * dist x y ^ 2
  pack_zero {X A} (i : v.Frame X A) : pack i 0 = 0
  pack_shift {X A} (i : v.Frame X A) (x t) :
    pack i (shift x t) = shift (pack i x) t
  arr_iff {X Y A B} (i : v.Frame X A) (j : v.Frame Y B) (f : Mor X Y) (x y) :
    T.arrow.arr (pack i x) f (pack j y) ↔ S.Stable (i.same j) x (i.map j f) y
  pack_act {X Y A B} (i : v.Frame X A) (j : v.Frame Y B) (e : IsoA X Y) (x) :
    pack j (S.act (i.mapIso j e) x) = T.arrow.tr e (pack i x)
  pack_sum {X Y A B} (i : v.Frame X A) (j : v.Frame Y B) (x y) :
    pack (i.sum j) (S.sum (i.same j) x y) = T.arrow.pair (pack i x) (pack j y)
  pack_proj {X Y A B} (i : v.Frame X A) (j : v.Frame Y B) (z) :
    pack i (S.proj (i.same j) z) = T.arrow.fst (pack (i.sum j) z)
  pack_rest {X Y A B} (i : v.Frame X A) (j : v.Frame Y B) (z) :
    pack j (S.rest (i.same j) z) = T.arrow.ker (pack (i.sum j) z)

class SceneTheory : Prop where
  exists_bridge {C : Ac.{0}} [Tensor C] [Rows C] {D : Ac.{0}}
    (S : LMS C) (v : Rows.View C D) : ∃ T, Nonempty (SceneBridge S v T)

end OAI.NumberTheory.Langlands.LMS
