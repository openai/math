module
public import OAI.NumberTheory.Langlands.LatticeModifications.Unit
import OAI.NumberTheory.Langlands.AcReassociation

/-! # Comparison through seating -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Tale
open PIT DG _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I D D' ι : Type} [AddCommGroup D] [AddCommGroup D']
  {M : Machine I} {R : M.Revision}
  [Serre.Available.{0}] {A : Ac.{0}} [Tensor A] {U : UFrame I}
  {s : Bench.Setting U M.bench}
  {f : Folio M D ι} {f' : Folio (M.revise R) D' ι}
  {c : s.Tinsel A} {L : Lab ι} {m : Seal.Mode}
  {a : Pan f L m c} {b : Pan f' L m c}
  (j : (pin f U).hedge.Includes (pin f' U).hedge)
  (k : (relief (pin f U).eff).Map (relief (pin f' U).eff))

local notation "F" => pin f U
local notation "F'" => pin f' U
local notation "J" => j.graph.box k

variable
  (d : ((pin f U).venue L m).C ⟶ ((pin f' U).venue L m).C)
  (g : ((pin f U).gen L m).post d.h ≅ ((pin f' U).gen L m).pre (j.graph.box k))
  (v : a.e.action.Move b.e.action (acFunctor d.h))

local notation "γ" => xport j k d g

local notation "Φ" => acFunctor d.h

variable {j k d g v}

lemma Copy.seating (h : Copy a b j k d g v) (x t) :
    (v.app ((F).X L m x) (c.via t)).hom ≫ₐ
      (Φ).map (a.cue.sit x t).hom ≫ₐ (γ ((F).plus x t)).hom =
      b.e.action.map (γ x).hom (aid (c.via t)) ≫ₐ (b.cue.sit ((J).obj x) t).hom := by
  obtain ⟨_,i,r⟩ := h
  erw [i,Mor.seq_assoc, ← r]
  rfl

lemma Copy.last (h : Copy a b j k d g v) (x)
    {o : (F).Open} {o' : (F').Open}
    (pa : a.cue.Steps o) (pb : b.cue.Steps o')
    (e : (F').line L m ((J).map (o.last x)) =
      (F').line L m (o'.last ((J).obj x))) :
    Unital v ((F).X L m x) := by
  have l :
      (Φ).map ((F).line L m (o.last x)) ≫ₐ (γ x).hom =
        (γ ((F).plus x (tUnit _))).hom ≫ₐ (F').line L m ((J).map (o.last x)) :=
    g.hom.naturality _
  have nat {y p q} (f : Mor p q) :
      (v.app y p).hom ≫ₐ (Φ).map (a.e.action.map (aid y) f) =
      b.e.action.map ((Φ).map (aid y)) f ≫ₐ (v.app y q).hom :=
    (v.natural (aid y) f).symm
  apply (γ x).hom_isIso.cancel_right.mp
  erw [← pa.last, ← b.e.action.unit_nat, ← pb.last]
  simp only [AF.map_seq,Mor.seq_assoc]
  erw [l,e, ← Mor.seq_assoc,nat,Mor.seq_assoc]
  erw [← Mor.seq_assoc ((Φ).map _), ← Mor.seq_assoc (v.app _ _).hom,h.seating,
    Mor.seq_assoc (b.e.action.map (γ x).hom _)]
  erw [← raₐ% b.e.action.map_seq, ← raₐ% b.e.action.map_seq]
  erw [AF.map_aid,Mor.aid_seq,Mor.seq_aid,Mor.aid_seq,Mor.seq_aid]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Tale
