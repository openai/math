module

public import OAI.NumberTheory.Langlands.LatticeModifications.AtlasMotion
public import OAI.NumberTheory.Langlands.AG.GD.Action

/-! # Actor on the universal atlas -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.uAtlas
open CategoryTheory AG

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] (σ : E ≃ E)
  {w : List (Step n E)} {l u l' u' : ℕ∞}

def action (h : Room w l u) :
    (isoJet.gd p k n E u).Action (returnLeg.base w l (latSpace.F p k n 1 σ)
      (𝟙 _)) where
  act := move h
  app_act := base_move h
  act_map _ _ _ _ := (map_move ..).symm
  act_id _ _ _ := move_refl ..
  act_comp _ _ _ _ e := move_follow _ _ _ e _ _ _ _

lemma equivariant_lower (h : Room w l u) (h' : Room w l' u')
    (hl : l' ≤ l) (hu : u' ≤ u) :
    (action p k σ h).Equivariant (action p k σ h')
      (isoJet.lowerMap hu) (returnLeg.lower _ _ _ hl) where
  over _ := rfl
  act _ _ _ := lower_move ..

end OAI.NumberTheory.Langlands.LatticeModifications.uAtlas
