module

public import OAI.NumberTheory.Langlands.LatticeModifications.AtlasAction
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedMotion
public import OAI.NumberTheory.Langlands.LatticeModifications.BranchGeometry

/-! # Actor on branch supports -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.uBranch
open _root_.CategoryTheory AG

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {σ : E ≃ E}
  {w : List (Step n E)} {a : ℕ} {t l u t' l' u' : ℕ∞}
  {X : Space k} {f : X ⟶ marked p k σ w}
  (r : MarkRange w a t l) (hf : marked.MapsBounded f a) (h : uAtlas.Room w l u)

def action : (isoJet.gd p k n E u).Action (project t l f ≫ returnLeg.base ..) where
  act := move r hf h
  app_act _ _ _ := rfl
  act_map _ _ _ _ := (map_move ..).symm
  act_id _ _ _ := move_refl ..
  act_comp _ _ _ _ e := move_follow _ _ _ _ _ e _ _ _ _

lemma equivariant_project :
    (action r hf h).Equivariant (uAtlas.action p k σ h) (GD.refl _) (project t l f) :=
  ⟨fun _ => rfl,fun _ _ _ => rfl⟩

lemma equivariant_lower (r' : MarkRange w a t' l') (h' : uAtlas.Room w l' u')
    (ht : t' ≤ t) (hl : l' ≤ l) (hu : u' ≤ u) :
    (action r hf h).Equivariant (action r' hf h')
      (isoJet.lowerMap hu) (lowerOver f ht hl) where
  over _ := rfl
  act _ _ _ := lowerOver_move r hf h _ _ _ r' ..

variable (p k σ) in
include r h in
abbrev pieceAction :
   (isoJet.gd p k n E u).Action (pieceProject p k σ w a t l ≫ returnLeg.base ..) :=
  action r marked.mapsBounded_piece h

variable (p k σ) in
lemma equivariant_piece :
    (pieceAction p k σ r h).Equivariant (uAtlas.action p k σ h) (GD.refl _) (pieceProject ..) :=
  equivariant_project r marked.mapsBounded_piece h

end OAI.NumberTheory.Langlands.LatticeModifications.uBranch
