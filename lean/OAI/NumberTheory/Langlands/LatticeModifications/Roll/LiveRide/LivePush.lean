module

public import OAI.NumberTheory.Langlands.LatticeModifications.Roll.LiveRide
import OAI.NumberTheory.Langlands.AcReassociation

/-! # Live rides transported through a module functor -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Roll.LiveRide

open _root_.CategoryTheory DG
open scoped Ac

variable {G : Graph} {T : Type} [Category* T]
    {C E N D : Ac.{0}} [Tensor N]
    {V : Roll G T C} {r : G.Carriage N} {F : AF C E} {s : ActionA E N}
    (k : V.LiveRide r F s) {t : ActionA D N} {i : AF E D}
    (b : s.ModData t i)

def post : V.LiveRide r (F.seq i) t where
  go x a p hx hy := (b.move _ _).trans (i.iso (k.go x a p hx hy))
  ray x a _ _ g hp hq ip iq := by
    dsimp only [AF.seq]
    rw [IsoA.trans_hom,IsoA.trans_hom,AF.iso_hom,AF.iso_hom,raₐ% b.natural,
        ← AF.map_seq,k.ray,AF.map_seq,Mor.seq_assoc]
  edge e a p hx hy ix iy := by
    dsimp only [AF.seq]
    rw [IsoA.trans_hom,IsoA.trans_hom,AF.iso_hom,AF.iso_hom,raₐ% b.natural,
        ← AF.map_seq,k.edge,AF.map_seq,Mor.seq_assoc]
  push x _ _ f p hx ia ib := by
    have h := b.natural (aid (F (V.obj x p))) f
    rw [AF.map_aid] at h
    dsimp only [AF.seq]
    rw [IsoA.trans_hom,IsoA.trans_hom,AF.iso_hom,AF.iso_hom,raₐ% h,
        ← AF.map_seq,k.push,AF.map_seq,Mor.seq_assoc]
  unit x := by
    obtain ⟨e,r⟩ := k.unit x
    refine ⟨e,fun p hx ix => ?_⟩
    dsimp only [AF.seq]
    rw [IsoA.trans_hom,AF.iso_hom,Mor.seq_assoc,← AF.map_seq,r]
    exact b.unit _
  assoc x a c := by
    obtain ⟨e,r⟩ := k.assoc x a c
    refine ⟨e,fun p hx ix iy iz => ?_⟩
    dsimp only [AF.seq]
    simp only [IsoA.trans_hom, AF.iso_hom]
    rw [show aid c = aid c ≫ₐ aid c from (Mor.seq_aid _).symm,
        t.map_seq,Mor.seq_assoc,Mor.seq_assoc,raₐ% b.natural,
        ← AF.map_seq,← AF.map_seq,r _ _ _ _ iz,AF.map_seq,
        raₐ% b.assoc]

end OAI.NumberTheory.Langlands.LatticeModifications.Roll.LiveRide
