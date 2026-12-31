module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.Piper
import OAI.NumberTheory.Langlands.AcReassociation

/-! # Per-year actor links on wires -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.Piper

open PIT
open scoped Ac

variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    {B : Bench} {p : Lamp B} {k : AF N B.N} (g : Piper p k)
    {X Y X' Y' : B.N} (a b : N)

def zip (X a) : IsoA (g.motor.t (p.eval X) a) (p.eval (X ⊗ₒ k a)) :=
  g.w.m.move X (k a)

theorem zip_natural (f : B.Arr X Y) :
    (g.motor.t.right a).map (p.eye.view.map f) ≫ₐ (g.zip Y a).hom =
      (g.zip X a).hom ≫ₐ p.eye.view.map (B.A.wr f (k a)) := by
  rw [g.motor_map,p.eye.view_wr]
  exact g.w.wr _ _

theorem zip_tune (X : B.N) {a b} (f : Mor a b) :
    g.motor.t.map (aid (p.eval X)) f ≫ₐ (g.zip X b).hom =
      (g.zip X a).hom ≫ₐ p.eye.view.map (B.F.map (X ◁ₐ k.map f)) := by
  have h := g.w.m.natural (aid X) (k.map f)
  rw [AF.map_aid] at h
  exact h

abbrev wire := (ActionA.regular B.N).restrict g.law.promote

theorem zip_unit (X) :
    (g.zip X _).hom ≫ₐ p.eye.view.map (B.F.map (g.wire.unit X).hom) = (g.motor.t.unit _).hom :=
  (g.w.m.promote.restrict g.law.promote).unit X

theorem zip_join (X) :
    (g.motor.t.right b).map (g.zip X a).hom ≫ₐ
      (g.zip _ b).hom ≫ₐ p.eye.view.map (B.F.map (g.wire.assoc X a b).hom) =
    (g.motor.t.assoc _ a b).hom ≫ₐ (g.zip X (a ⊗ₒ b)).hom :=
  (g.w.m.promote.restrict g.law.promote).assoc X a b

def link (i : IsoA (X ⊗ₒ k a) X') : IsoA (g.motor.t (p.eval X) a) (p.eval X') :=
  (g.zip X a).trans (p.eval.iso i)

theorem link_hom (i : IsoA (X ⊗ₒ k a) X') :
    (g.link a i).hom = (g.zip X a).hom ≫ₐ p.eye.view.map (B.F.map i.hom) := rfl

variable {a b}

theorem link_natural (i : IsoA (X ⊗ₒ k a) X') (j : IsoA (Y ⊗ₒ k a) Y')
    {f : B.Arr X Y} {f' : B.Arr X' Y'}
    (h : B.A.wr f (k a) ≫ₐ B.F.map j.hom = B.F.map i.hom ≫ₐ f') :
    (g.motor.t.right a).map (p.eye.view.map f) ≫ₐ (g.link a j).hom =
      (g.link a i).hom ≫ₐ p.eye.view.map f' := by
  rw [link_hom,link_hom,raₐ% zip_natural,← AF.map_seq,h,AF.map_seq,Mor.seq_assoc]

theorem link_tune (f : Mor a b)
    (i : IsoA (X ⊗ₒ k a) X') (j : IsoA (X ⊗ₒ k b) Y') {r : B.Arr X' Y'}
    (h : B.F.map (X ◁ₐ k.map f) ≫ₐ B.F.map j.hom = B.F.map i.hom ≫ₐ r) :
    g.motor.t.map (aid (p.eval X)) f ≫ₐ (g.link b j).hom =
    (g.link a i).hom ≫ₐ p.eye.view.map r := by
  rw [link_hom,link_hom,raₐ% zip_tune,← AF.map_seq,h,AF.map_seq,Mor.seq_assoc]

theorem link_unit (i : IsoA (X ⊗ₒ k (tUnit N)) X') {r : B.Arr X' X}
    (h : B.F.map i.hom ≫ₐ r = B.F.map (g.wire.unit X).hom) :
    (g.link (tUnit N) i).hom ≫ₐ p.eye.view.map r = (g.motor.t.unit _).hom := by
  rw [link_hom,Mor.seq_assoc,← AF.map_seq,h,zip_unit]

theorem link_join (i : IsoA (X ⊗ₒ k a) X') (j : IsoA (X' ⊗ₒ k b) Y)
    (l : IsoA (X ⊗ₒ k (a ⊗ₒ b)) Y') {r : B.Arr Y Y'}
    (h : B.A.wr (B.F.map i.hom) (k b) ≫ₐ B.F.map j.hom ≫ₐ r =
      B.F.map (g.wire.assoc X a b).hom ≫ₐ B.F.map l.hom) :
    (g.motor.t.right b).map (g.link a i).hom ≫ₐ (g.link b j).hom ≫ₐ p.eye.view.map r =
    (g.motor.t.assoc _ a b).hom ≫ₐ (g.link (a ⊗ₒ b) l).hom := by
  rw [link_hom,link_hom,link_hom,AF.map_seq,Mor.seq_assoc,Mor.seq_assoc,raₐ% zip_natural]
  rw [← AF.map_seq,← AF.map_seq,h,AF.map_seq,raₐ% zip_join]

theorem link_cut (i : IsoA (X ⊗ₒ k a) X') (s : Sb (p.eval X)) :
    (g.link a i).hom.push ((g.motor.t.right a).sub s) =
      (p.eval.map i.hom).push (g.w.cyl (k a) s) := by
  rw [link_hom,Mor.seq_push]
  change (p.eval.map i.hom).push ((g.zip _ _).hom.push (((g.motor.t.right a).map s.incl).range)) = _
  rw [g.motor_map]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.Piper
