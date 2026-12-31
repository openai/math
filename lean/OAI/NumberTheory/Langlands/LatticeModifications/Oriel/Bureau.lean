module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Dock
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Carve

/-! # Wh comparison and additivity interface -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe Filter

open Supply PIT Emission XP
open scoped Ac

section

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  (x : Years K T) (U : UFrame I) (b : x.Buttons) (s : ℕ → ℕ)
  (c : Seal.Mode) (F : Face) (m : T.Records) (w : (x.scene U F m).seed.Obj)

structure Bureau : Prop where
  leads {P Q X Y} {f : X ⟶ ((x.scene U F m).gen c).obj w} {g : Y ⟶ _} :
    Carve U b s c F m w P f → Carve U b s c F m w Q g →
    Below (m.station U F) P Q → Leads f g
  same {P Q X Y} {f : X ⟶ ((x.scene U F m).gen c).obj w} {g : Y ⟶ _} :
    Carve U b s c F m w P f → Carve U b s c F m w Q g →
    Twin (m.station U F) P Q → Same f g
  top {P X} {f : X ⟶ ((x.scene U F m).gen c).obj w} :
    Carve U b s c F m w P f → Below (m.station U F) ⊤ P → IsIso f
  dock {P Q R X Y Z} {f : X ⟶ ((x.scene U F m).gen c).obj w} {g : Y ⟶ _} {h : Z ⟶ _} :
    Carve U b s c F m w P f → Carve U b s c F m w Q g → Carve U b s c F m w R h →
    Twin (m.station U F) P (Q ⊓ R) →
    Below (m.station U F) ⊤ (Q ⊔ R) →
    Dock (C := (x.venue U c F m).C.triCat) f g h

end

class BureauAPI : Prop where
  bureau [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
      (x : Years K T) (U : UFrame I) (b : x.Buttons) (s : ℕ → ℕ)
      (c : Seal.Mode) (F : Face) (m : T.Records) (w) :
    Bureau x U b s c F m w

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
