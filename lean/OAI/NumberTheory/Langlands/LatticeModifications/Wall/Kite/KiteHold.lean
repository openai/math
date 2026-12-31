module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.KiteLayer
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kite.KiteGear

/-! # Action data on the wings -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space QC

open GD AG.Wing

namespace Kite

variable {R : Roster} {W : Shape R} {T : Trait W} {ι : Type}
variable {l m : ℕ} {n : ℕ+} {K : Kite W ι l}

def Moves (R : Roster) : Prop :=
  ∀ ⦃X Y : Space R.k⦄ ⦃G : GD X⦄ ⦃H : GD Y⦄ ⦃f : X ⟶ Y⦄
    (u : G.Map H f) [IsIso f] [IsIso u.arr], Approximable R.p G ↔ Approximable R.p H

namespace Gear
variable (g : K.Gear T n)

def sling : ((Layer.plain W l).reframe T).Sling (air T l) (𝟙 _) K.F.π K.F.π :=
  ⟨GD.refl _, rfl, g.lamp.act⟩

def hanger {X : Space R.k} {f : X ⟶ (W.table l).perfection R.p}
    (a : (W.costume l).Action f) :
    (W.atlasAct l).Sling (W.costume l) (W.script l) (f ≫ CategoryTheory.inv (W.script l)) f :=
  ⟨W.costumeMap l, by simp, a⟩

def hold : K.Hold T where
  y := g.sling.hold
  s := (hanger g.display.S).hold
  c := (hanger g.display.C).hold
  q := (hanger g.display.Q).hold
  d := (hanger g.display.D).hold

lemma approximates (tr : Moves R) :
    Approximable R.p g.hold.S.gd ∧ Approximable R.p g.hold.Q.gd := by
  have aux {X : Space R.k} {f : X ⟶ (W.table l).perfection R.p}
      (a : (W.costume l).Action f) :
      Approximable R.p (hanger a).slide.gd ↔ Approximable R.p a.gd := by

    have : IsIso (hanger a).map.arr := inferInstanceAs (IsIso (W.costumeMap l).arr)
    exact @tr _ _ _ _ _ (hanger a).through _ (hanger a).through_iso
  exact ⟨(aux _).mpr g.approx.S, (aux _).mpr g.approx.Q⟩

lemma eq_q : g.hold.Q.act.Equivariant g.hold.C.act (K.base.q.perfection R.p) :=
  (hanger g.display.Q).slide_inner (hanger g.display.C) rfl g.display.q

lemma eq_d : g.hold.D.act.Equivariant g.hold.C.act (K.base.d.perfection R.p) :=
  (hanger g.display.D).slide_inner (hanger g.display.C) rfl g.display.d

lemma eq_ds : g.hold.D.act.Equivariant g.hold.S.act (K.base.ds.perfection R.p) :=
  (hanger g.display.D).slide_inner (hanger g.display.S) rfl g.display.ds

lemma eq_dq : g.hold.D.act.Equivariant g.hold.Q.act (K.base.dq.perfection R.p) :=
  (hanger g.display.D).slide_inner (hanger g.display.Q) rfl g.display.dq

include g in
lemma olive_eq : W.olive l ≫ 𝟙 _ = W.script l ≫ K.F.sp := by
  rw [g.good.flam, Shape.flam]; simp

lemma eq_rs : g.hold.S.act.Equivariant g.hold.M.act K.F.rs :=
  (hanger g.display.S).slide_eqv g.sling g.wick g.olive_eq
    (W.olive_equivariant l T) g.chain g.display.rs

lemma eq_rq : g.hold.Q.act.Equivariant g.hold.M.act K.F.rq :=
  (hanger g.display.Q).slide_eqv g.sling g.wick g.olive_eq
    (W.olive_equivariant l T) g.chain g.display.rq

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kite.Gear
