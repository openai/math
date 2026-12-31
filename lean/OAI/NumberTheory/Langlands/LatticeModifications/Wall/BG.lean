module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Full
public import OAI.NumberTheory.Langlands.Backdrop
public import OAI.AlgebraicGeometry.Langlands.CFF.Net

/-!
# Backgrounds with specializations
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AlgebraicGeometry.Langlands
open CategoryTheory AG Shape

variable {R : Roster} {S : Shape R} {O : Layer S} {X : Special O}

namespace RootPt

variable {A B C : R.Alg} (x : RootPt X A)

lemma map_comp (f : A ⟶ B) (g : B ⟶ C) : (x.map (f ≫ g)) = (x.map f).map g :=
  RootPt.ext (x.badge.map_comp ..) (X.space.map_comp ..)

def score : S.Score A := x.badge.score

lemma score_map (f : A ⟶ B) : (x.map f).score = x.score.map f.hom.toRingHom :=
  Badge.score_map ..

lemma event_subset_map [PerfectRing A R.p] [PerfectRing B R.p]
    {D : Setting R} (r : Reading D O) (f : A ⟶ B) :
    x.event r ⊆ (x.map f).event r := by
  intro d hd
  change r.pick (x.badge.map f).inspector d = X.map.app (X.space.map f x.pt)
  rw [← Badge.map_inspector, ← r.map, X.map.naturality]
  exact congrArg _ hd

end RootPt


structure BG (X : Special O) (D : CFF.FunctionField R.k) (T : Finset D.Places) where
  main : RootPt X (D.Reg T)
  sat (w) : RootPt X (D.Loc w)
  seam (w : D.Places) : S.Actor ⊤ D.Gen
  fits (w) : (seam w).Fits 0
  compat (w) :
    (main.map (D.regGen _)).act (seam w) (fits w) = (sat w).map (D.locGen w)
  off (w) (h : w ∉ T) : main.map (D.regLoc h) = sat w
  seam_off (w) : w ∉ T → seam w = 1
  temper : (main.score.map (D.regGen _).hom.toRingHom).Temper D
  balanced : (main.score.map (D.regGen _).hom.toRingHom).Balanced D

variable {D : CFF.FunctionField R.k} {T : Finset D.Places}

namespace BG

variable (b : BG X D T)

def gen : RootPt X D.Gen := b.main.map (D.regGen _)

def center (w : D.Places) : RootPt X (baseAlg R.k) := (b.sat w).map (D.locRes w)

def backdrop : Backdrop S D T where
  main := b.main.score
  sat w := (b.sat w).score
  compat w := by
    change ((b.sat w).score.map (D.locGen w).hom.toRingHom).strings =
      (b.main.score.map (D.regGen _).hom.toRingHom).strings
    rw [← RootPt.score_map,← RootPt.score_map, ← b.compat]
    exact Badge.strings_act ..
  off w h := by
    change (b.sat w).score.map (D.locGen w).hom.toRingHom =
      b.main.score.map (D.regGen _).hom.toRingHom
    rw [← RootPt.score_map,← RootPt.score_map, ← b.off w h, ← RootPt.map_comp]
    rfl
  temper := b.temper
  balanced := b.balanced

variable {L : Setting R} (r : Reading L O)

def event : Set L.Stone :=
  b.main.event r ∩ ⋂ w ∈ T, (b.sat w).event r

lemma event_clopen : IsClopen (b.event r) :=
  (b.main.event_clopen r).inter (isClopen_biInter_finset fun _ _ => RootPt.event_clopen ..)

lemma event_sat (w) : b.event r ⊆ (b.sat w).event r := by
  intro _ h
  by_cases hw : w ∈ T
  · exact Set.mem_iInter₂.mp h.2 w hw
  rw [← b.off w hw]
  exact RootPt.event_subset_map _ _ _ h.1

end BG

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
