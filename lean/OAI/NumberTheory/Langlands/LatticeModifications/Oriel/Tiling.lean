module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Carve
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Admission
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Augment

/-! # Tiling along horizontal entry -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe Filter

open Supply PIT Emission XP
open scoped Ac

section
variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
variable (U : UFrame I) (b : x.Buttons) (s : ℕ → ℕ)
  (c c' : Seal.Mode) (F : Face) (m : T.Records) (G : Face) (n : T.Records)

/-- The old paint and new paint agree on old plain words,
allowing high twin replacement in the old paint. No matching of
other yaws required. -/
def Overlap (P : Paint x m) (Q : Paint x n) :=
  ∃ P' : Paint x m, Twin (m.station U F) P P' ∧
    ∀ᶠ i in U.f, ∀ A ⊆ (m.kit i).tokens, A.Fits F → A.Plain →
      HEq (P'.cut i A) (Q.cut i A)

abbrev via (j : (x.stage U).Includes F m G n) :=
  ((x.scene U G n).gen c).pre (j.seeds F.plainHead.eff)

/-- Record comparison through horizontal entry points. -/
def TilesThrough :=
  ∀ (j : (x.stage U).Includes F m G n) {r k},
    let L := x.scene U F m
    let g := via U c' F m G n j
    L.Points c (x.venue U c' G n) (F.route G) g r k →
    ∀ (i : (L.gen c).post k.h ≅ g)
      {w : L.seed.Obj} {P Q X Y} (f : X ⟶ _) (h : Y ⟶ _),
      Carve U b s c F m w P f →
      Carve U b s c' G n ((j.seeds F.plainHead.eff).obj w) Q h →
      Overlap U F m n P Q →
      Same (k.h.map f ≫ i.hom.app w) h

end

class TileAPI : Prop where
  tiles [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
      {x : Years K T} {U : UFrame I} (b : x.Buttons) (s : ℕ → ℕ)
      (c : Seal.Mode) {c' F m G n r} :
    Theme.Records.Augment U F m G n r →
    (x.stage U).Admits c' F G n →
    TilesThrough U b s c c' F m G n

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
