module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Coordinates
public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Passport
public import OAI.NumberTheory.Langlands.DG.UnderlyingFunctor
public import OAI.NumberTheory.Langlands.DG.QuiverRep

/-! # Rays of marked translations -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Chord

open CategoryTheory DG

def all : Seg := ⟨0, 1, (show (0 : ℚ) < 1 from zero_lt_one)⟩

namespace Ray

variable {A B : Type*} [Category* A] [Category* B]

def map (X : Ray A) (F : A ⥤ B) : Ray B where
  obj t := F.obj (X.obj t)
  seg s := F.map (X.seg s)
  half s := (F.map_comp ..).symm.trans (congrArg F.map (X.half s))

structure Link (X Y : Ray A) where
  app (t) : X.obj t ≅ Y.obj t
  nat (s) : X.seg s ≫ (app s.r).hom = (app s.l).hom ≫ Y.seg s

attribute [reassoc] Link.nat

def Tracks (X Y : Ray A) : Prop := Nonempty (Link X Y)

variable {X Y Z : Ray A}

theorem Tracks.refl : Tracks X X :=
  ⟨⟨fun _ => .refl _, fun _ => by simp⟩⟩

theorem Tracks.symm : Tracks X Y → Tracks Y X
  | ⟨a⟩ => ⟨⟨fun t => (a.app t).symm, fun s => by
      simp only [Iso.symm_hom]
      rw [Iso.eq_inv_comp, ← Category.assoc, ← a.nat]
      simp⟩⟩

theorem Tracks.trans : Tracks X Y → Tracks Y Z → Tracks X Z
  | ⟨a⟩, ⟨b⟩ => ⟨⟨fun t => a.app t ≪≫ b.app t, fun _ => by
      simp [a.nat_assoc, b.nat]⟩⟩


theorem Tracks.map (h : Tracks X Y) (F : A ⥤ B) :
    Tracks (X.map F) (Y.map F) := by
  obtain ⟨a⟩ := h
  exact ⟨⟨fun t => F.mapIso (a.app t), fun s => by
    have e := congrArg F.map (a.nat s)
    rw [Functor.map_comp, Functor.map_comp] at e
    exact e⟩⟩

theorem Tracks.iso (X : Ray A) {F K : A ⥤ B} (i : F ≅ K) :
    Tracks (X.map F) (X.map K) :=
  ⟨⟨fun _ => i.app _, fun _ => i.hom.naturality _⟩⟩

abbrev post {G : Graph} (X : Ray (G.Rep A)) (F : A ⥤ B) : Ray (G.Rep B) :=
  X.map (Graph.Rep.postF F)

end Ray

/-- Ray of shifts, starting at the identity. -/
structure Streak (C : DGCat.{0}) extends Ray (Enh C C) where
  base : Nonempty (obj 0 ≅ C.eta)

namespace Streak

open Collapse

variable {C : DGCat.{0}} (S : Streak C)

def on {G : Graph} (x : G.Rep C.Obj) : Ray (G.Rep C.Obj) :=
  S.toRay.map (underlying C C ⋙ x.postMap)

/-- The whole segment represents the mark on each object. -/
def Hits (m : Mark C) : Prop :=
  ∀ x : C.Obj, ∃ i : x ≅ (S.obj all.l).ob x, ∃ j : (S.obj all.r).ob x ≅ m.obj x,
    m.arrow x = i.hom ≫ atV (S.seg all) x ≫ j.hom

def mark : Mark C :=
  ⟨_, S.base.some.inv ≫ S.seg all⟩

theorem hits : S.Hits S.mark := by
  intro x
  refine ⟨(underlyingIso S.base.some.symm).app x, .refl _, ?_⟩
  exact (atV_comp S.base.some.inv (S.seg all) x).trans
    (congrArg (fun g => atV S.base.some.inv x ≫ g)
      (Category.comp_id (atV (S.seg all) x)).symm)

end Streak

open Lab

variable {ι : Type} {L : Lab ι}

/-- All shifts of a streak translate quotes. -/
def Runs (V : Venue L) (S : Streak V.C) (v : ι → ℝ) : Prop :=
  ∀ (t : I) z, z ∈ L.ctube →
    V.P.Quotes V.P (S.obj t).ob (z - rc ((t.val : ℝ) • v)) z 1

end OAI.NumberTheory.Langlands.LatticeModifications.Chord
