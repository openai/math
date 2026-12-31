module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Cashier.Poster
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Slate.Project
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Cube
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.CubeFire

/-!
# Visiting the paired pin
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}


open Salaire Cache.Freight Hold Camera

set_option autoImplicit false

variable [Serre.Available.{0}] [Db.Law] {X Y Z : Face}
  {O : Objective (f.years I) U Y m} {g : Focus O} {e : Spool f U}

/-- Static stand certified by a degree-one wave. -/
structure Stand (X Y Z : Face) (s : Photo f U m) where
  estate : Estate (f.years I) U m X Y Z
  mark : I → Qty
  wave : Wave (f.years I) U m X s.box s.w mark 1

namespace Stand

variable {s : Photo f U m} (a : Stand X Y Z s)

abbrev wheel (w) := Gear.pair a.estate w a.wave

variable (w : Bool) (x : Cashier g) (k : Camera e g) (l : Lens g)
  (p : O.Token) (hp : O.fol.roll.live O.root p)

abbrev visit :=
  Cashier.visit (x := x) (a.wheel w) k l (k.pin s) p hp hp

abbrev loaded (g : Focus O) (s : Photo f U m) :=
  g.slate (install O s.tray) p hp

abbrev roller (g : Focus O) (s : Photo f U m) :
    Mor ((g.slate O.root p hp).tray ⊗ₒ s.tray) (loaded p hp g s).tray :=
  (g.l.bound.rollout O.root s.tray p hp).hom

abbrev tape (s : Photo f U m) :=
  cube w s.box O.fol.stamp.batch O.root.1.val p.val.box

set_option backward.isDefEq.respectTransparency.types false in
lemma unfolded :
    a.visit w x k l p hp =
      (f.see U).map ((l.photo p hp).ι ⊗ₐ s.ι) ≫ₐ
      (f.see U).map (Slate.roll (roller p hp g s)) ≫ₐ
      (loaded p hp g s).solo.hom ≫ₐ mealMap U (f.lamp m) (tape w p s) := by
  unfold visit Cashier.visit Gear.link
  erw [← Mor.seq_assoc (g.ready.snap _ _ _).hom, x.frame]
  change (k.read l p hp _).hom ≫ₐ (g.Γ p).map (k.pin s) ≫ₐ
    (g.frame (install O s.tray) p hp ≫ₐ (loaded p hp g s).solo.hom) ≫ₐ
      mealMap U (f.lamp m) (tape w p s) = _
  rw [Mor.seq_assoc, ← Mor.seq_assoc ((g.Γ p).map _), ← Mor.seq_assoc, k.pin_frame,
    Mor.seq_assoc]
  rfl

lemma north (b : (l.photo p hp).Poses s.toSlate) :
    a.visit true x k l p hp = (l.photo p hp).twice s := by
  have h : Slate.Fires (z := b.slate) (roller p hp g s) (tape true p s) b.weave :=
    fun i => cube_fire true s.box i O.fol.stamp.batch O.root.1.val p.val.box
  erw [a.unfolded, h.north b]
  rfl

lemma south (b : s.Poses (l.photo p hp).toSlate) :
    a.visit false x k l p hp =
      (f.see U).map (tBraid _ _).hom ≫ₐ s.twice (l.photo p hp) := by
  have h : Slate.Fires (z := b.slate) (roller p hp g s) (tape false p s)
      ((tBraid _ _).hom ≫ₐ b.weave) :=
    fun i => cube_fire false s.box i O.fol.stamp.batch O.root.1.val p.val.box
  erw [a.unfolded, h.south b]
  erw [← Mor.seq_assoc ((f.see U).map (_ ⊗ₐ _)), ← AF.map_seq, tBraid_nat,
    AF.map_seq, Mor.seq_assoc]
  rfl

end Stand
end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
