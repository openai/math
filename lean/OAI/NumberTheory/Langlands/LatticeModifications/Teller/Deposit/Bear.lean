module
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Rail
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Voucher

/-! # Carrying pegs horizontally across the door -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit
open PIT Supply Wall Cache Emission _root_.CategoryTheory DG

private theorem carry {G H J : Graph}
    {C D : Type} [Category C] [Category D]
    (A : (G.box H).Rep C) (B : (G.box J).Rep D)
    (d : H.Map J) (s : H.Obj) {a b : G.Obj}
    {X Y : C} (f : X ⟶ Y) (i : X ≅ A.obj (a,s)) (j : Y ≅ A.obj (b,s))
    (g : B.obj (a,d.obj s) ⟶ B.obj (b,d.obj s))
    (e : G.edge a b)
    (o : f ≫ j.hom = i.hom ≫ (A.row s).map e)
    (n : g = (B.row (d.obj s)).map e) :
    ∃ z,
      f ≫ j.hom = i.hom ≫ A.map z ∧
      g ≫ (Iso.refl _).hom = (Iso.refl _).hom ≫
        (B.pre ((Graph.Map.id G).box d)).map z := by
  refine ⟨.horizontal e _,o,?_⟩
  rw [Iso.refl_hom,Iso.refl_hom,Category.comp_id,Category.id_comp]
  exact n

variable [Serre.Available.{0}]
    {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
    {r : Roster} {S : Wall.Shape r} {P : Counter S F}
    (D : Deposit (m.station U F) (x.wide p m) P)

abbrev startGen (x : Years K T) (U : UFrame I) (F : Face) (m : T.Records) :=
  (((x.stage U).bill F m).studio.stage F.cone).gen .direct

abbrev endGen :=
  (D.paint.bill.studio.shadow D.berth.mint).pre D.door

open Cache.Stand

set_option backward.isDefEq.lazyProjDelta false
theorem horizontal {a b : (x.garden U F m).grove.V}
    {X Y : (venue x U F m).C.Obj} (f : X ⟶ Y)
    (i : X ≅ (gen x U F m).obj (a, 0))
    (j : Y ≅ (gen x U F m).obj (b, 0))
    (g : D.endGen.obj (a, 0) ⟶ D.endGen.obj (b, 0))
    (e : (x.garden U F m).grove.edge a b)
    (o : f ≫ j.hom = i.hom ≫ mapGrain x U F m a.2 b.2 e)
    (n : g = (D.berth.seed.row 0).map e) :
    ∃ z,
      f ≫ j.hom = i.hom ≫ (startGen x U F m).map (i := (a,0)) (j := (b,0)) z ∧
      g ≫ (Iso.refl _).hom = (Iso.refl _).hom ≫ D.endGen.map z := by
  exact carry (gen x U F m) D.berth.seed
    (relief.reindex 0 (fun _ _ => P.costs.E.zero_mem)) 0 f i j g e o n

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit
