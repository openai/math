module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LWire
public import OAI.NumberTheory.Langlands.ShadowBase
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedTI
import OAI.NumberTheory.Langlands.LWireBasic
import OAI.NumberTheory.Langlands.ArrowTensor

/-! # Scalars at a level -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C D E : Ac} [Tensor C] [Tensor D] [Tensor E]

theorem TFun.seq_mapUnit (F : TFun C D) (G : TFun D E) (a) :
    (F.seq G).mapUnit a = G.mapUnit (F.mapUnit a) := by
  simp [mapUnit]

theorem TFun.mapUnit_congr {F G : TFun C D} (i : AI F.toAF G.toAF) (a) :
    F.mapUnit a = G.mapUnit a := by
  have h := i.natural (tScalar a (tUnit C))
  rw [F.map_tScalar, G.map_tScalar] at h
  rw [tScalar_nat] at h
  have h := (i.app (tUnit C)).hom_isIso.cancel_left.mp h
  have h := congrArg (fun f => G.unit.hom ≫ₐ f) h
  rw [← tScalar_nat, ← tScalar_nat, tScalar_unit, tScalar_unit] at h
  exact G.unit.hom_isIso.cancel_right.mp h

namespace ArithmeticIntersections.Arith.TMap

variable {R S : Arith} (m : TMap R S)

def kMap : R.k →+* S.k :=
  S.kEnd.symm.toRingHom.comp (m.cT.mapUnitHom.comp R.kEnd.toRingHom)

theorem kMap_eq (a) : S.kEnd (m.kMap a) = m.cT.mapUnit (R.kEnd a) := rfl

end ArithmeticIntersections.Arith.TMap

namespace FundamentalCurve.Tower.Level

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable (L : T.Level)

def scalarHom : B.k →+* L.H.k :=
  L.H.kEnd.symm.toRingHom.comp
    (((L.horiz false).F.seq L.H.objT).mapUnitHom.comp B.R.scalarsN.toRingHom)

theorem realize_scalarHom (a : B.k) :
    (L.horiz false).realize.kMap (L.scalarHom a) = a := by
  apply B.R.kEnd.injective
  change (L.horiz false).realize.cT.mapUnit (
    ((L.horiz false).F.seq L.H.objT).mapUnit (B.R.scalarsN a)) = _
  rw [← TFun.seq_mapUnit, TFun.mapUnit_congr
    (G := B.R.nInclT.seq B.R.objT) (L.horiz false).realize.cAI]
  rw [TFun.seq_mapUnit, TFun.mapUnit, TFun.mapUnit]
  change aid _ ≫ₐ ((aid _ ≫ₐ B.R.kEnd a ≫ₐ aid _) ≫ₐ aid _) = _
  simp

def scalar : B.k ≃+* L.H.k where
  __ := L.scalarHom
  invFun := (L.horiz false).realize.kMap
  left_inv := L.realize_scalarHom
  right_inv _ := (L.horiz false).realize.kMap.injective (L.realize_scalarHom _)

end FundamentalCurve.Tower.Level

end OAI.NumberTheory.Langlands
end

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable (L : T.Level)

theorem map_scalar (X : B.R.N) (a : B.k) :
    L.H.obj.map ((L.horiz false).F.map (tScalar (B.R.scalarsN a) X)) =
      tScalar (L.H.kEnd (L.scalar a)) (L.wire X).obj :=
  ((L.horiz false).F.seq L.H.objT).map_tScalar ..

theorem liftArrow_scalar (X : B.R.NG) (a : B.k) :
    L.liftArrow ((L.wire X).map (L.wire X)
      (tScalar (L.H.kEnd (L.scalar a)) (L.wire X).obj)) =
        B.R.scalarNG a X := by
  erw [← L.map_scalar X a]
  exact (L.liftArrow_map _).trans (B.R.nWeakT.map_tScalar ..)

theorem kMap_scalar (L' : T.Level)
    (m : Arith.BasedTMap (L.horiz false).F (L'.horiz false).F)
    (a : B.k) : m.kMap (L.scalar a) = L'.scalar a := by
  apply L'.H.kEnd.injective
  exact (TFun.seq_mapUnit ((L.horiz false).F.seq L.H.objT) m.cT
    (B.R.scalarsN a)).symm.trans (TFun.mapUnit_congr
      (G := (L'.horiz false).F.seq L'.H.objT) m.cAI _)

theorem kMap_self (m : Arith.BasedTMap (L.horiz false).F (L.horiz false).F)
    (a : L.H.k) : m.kMap a = a := by
  obtain ⟨a, rfl⟩ := L.scalar.surjective a
  exact L.kMap_scalar L m a

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
end

/-! # Tensor comparisons on horizontal wires -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable (L : T.Level) {X Y X' Y' : B.R.NG}

def wireMul (X Y : B.R.NG) :
    IsoA (C := L.H.B) ((L.wire X).tensor (L.wire Y)) (L.wire (X ⊗ₒ Y)) :=
  (L.horiz false).F.mul X Y

def wireUnit :
    IsoA (tUnit L.H.B) (L.wire (tUnit B.R.NG)) :=
  (L.horiz false).F.unit

def wireBip (X Y : B.R.NG) :
    IsoA (C := L.H.B) (L.wire (bip X Y)) ((L.wire X).bip (L.wire Y)) :=
  (L.horiz false).F.bipIso X Y

def wireTensor (f : Mor (L.wire X).gen (L.wire X').gen)
    (g : Mor (L.wire Y).gen (L.wire Y').gen) :
    Mor (L.wire (X ⊗ₒ Y)).gen (L.wire (X' ⊗ₒ Y')).gen :=
  L.H.gen.map (L.wireMul X Y).inv ≫ₐ f ⊗ₐ g ≫ₐ L.H.gen.map (L.wireMul X' Y').hom

theorem liftArrow_tensor (f : Mor (L.wire X).gen (L.wire X').gen)
    (g : Mor (L.wire Y).gen (L.wire Y').gen) :
    L.liftArrow (L.wireTensor f g) = L.liftArrow f ⊗ₐ L.liftArrow g := by
  refine ((L.horiz false).realize.arrow_tensor f g).trans ?_
  change B.R.gen.map (aid (B.R.nIncl (X ⊗ₒ Y))) ≫ₐ _ ≫ₐ
    B.R.gen.map (aid (B.R.nIncl (X' ⊗ₒ Y'))) = _
  rw [AF.map_aid, AF.map_aid, Mor.aid_seq, Mor.seq_aid]
  rfl

theorem wireTensor_natural (L' : T.Level)
    (m : Arith.BasedTMap (L.horiz false).F (L'.horiz false).F)
    (f : Mor (L.wire X).gen (L.wire X').gen)
    (g : Mor (L.wire Y).gen (L.wire Y').gen) :
    m.arrow (L.wireTensor f g) = L'.wireTensor (m.arrow f) (m.arrow g) :=
  m.arrow_tensor f g

theorem wire_rank (X : B.R.NG) :
    (L.wire X).rank = (B.R.ofNG X).rank :=
  ((L.horiz false).realize.rank_eq _).symm.trans
    (B.R.rank_iso ((L.horiz false).realize.giso X))

theorem wire_deg (X : B.R.NG) :
    (L.wire X).deg = (B.R.ofNG X).deg :=
  ((L.horiz false).realize.deg_eq _).symm.trans
    (B.R.deg_iso ((L.horiz false).realize.ciso X))
