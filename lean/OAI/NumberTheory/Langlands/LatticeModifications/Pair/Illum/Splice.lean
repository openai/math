module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear.Camera
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic

/-! Composite gel -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open DG _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


variable {H J K : Heart} {X : Mint H} {Y : Mint J} {Z : Mint K}
    {U : AF H.C J.C} {V : AF J.C K.C} {W : AF H.C K.C}
    (p : Postage X Y U) (q : Postage Y Z V) (r : AI W (U.seq V))

@[implicit_reducible]
def Postage.splice : Postage X Z W where
  send := p.send.seq q.send
  showprice := by
    simpa only [Gear.seq_code,mul_one] using p.showprice.trans q.showprice
  fee := ((r.pre X.H0).trans (p.fee.post V)).trans (q.fee.pre p.send.ac)

variable [Gear.Gels] {A B C : DGCat.{0}}
variable {p q} {f : Gear A B} {g : Gear B C}
    {x : Gear A X.metal.C} {y : Gear B Y.metal.C} {z : Gear C Z.metal.C}
    (i : PrismGel p x f y) (j : PrismGel q y g z)

def PrismGel.splice : PrismGel (p.splice q r) x (f.seq g) z where
  iso := Functor.isoWhiskerRight i.iso q.send.h ≪≫ Functor.isoWhiskerLeft f.h j.iso
  gel := by
    have l := (Gear.slideLeft x p.send q.send).mp (i.gel.post q.send)
    have h := (Gear.slideRight f g z).mpr (j.gel.pre f)
    exact ((Gear.slideRight f y q.send).mp l).trans h


theorem flash_splice [Stable A] [Stable B] [Stable C] :
    (i.splice r j).flash =
      (((r.pre (x.ac.seq X.H0)).trans (i.flash.post V)).trans (j.flash.pre f.ac)) := by
  refine AI.ext fun a => ?_
  let b := f.ac a
  let d := x.ac a
  let I := (aiso i.iso).app a
  let J := (aiso j.iso).app b
  let R := (r.app (X.H0 d)).hom
  let K := (p.fee.app d).hom
  change
    (((R ≫ₐ V.map K) ≫ₐ (q.fee.app _).hom) ≫ₐ Z.H0.map (q.send.ac.map I.hom ≫ₐ J.hom)) =
    (R ≫ₐ V.map (K ≫ₐ Y.H0.map I.hom)) ≫ₐ (q.fee.app _).hom ≫ₐ Z.H0.map J.hom
  have h := q.fee.natural I.hom
  rw [AF.seq_map,AF.seq_map] at h
  erw [Z.H0.map_seq,V.map_seq]
  simp only [Mor.seq_assoc]
  erw [← Mor.seq_assoc (V.map (Y.H0.map I.hom)),h,Mor.seq_assoc]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
