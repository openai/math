module

public import OAI.NumberTheory.ShaFiniteness.Activation.Fresh
public import OAI.NumberTheory.ShaFiniteness.Direct.Contain

/-!
# Spectator-channel containments in the branch action
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.BAction

open Stage Obj OAI.NumberTheory.RankCircuits NSA Op

variable {D : Script} {C : Stage} {V : C.Obj} {P : BAction D V}
variable {X Y : V.Cut} {T : D.Bop}

lemma Split.act_map_le (hx : P.Split X) (ht : T.Rat)
    (h : ∀ σ, (P.vert (T σ)).map X ≤ Y) :
    (P.act T).map X ≤ Y := by
  refine P.branch_le_imp_le fun σ => ?_
  rw [P.branch_act σ ht]
  exact ((P.vert _).map_mono (hx σ)).trans (h σ)

variable (P) [C.Full] {ι κ : Type} [Fintype ι] [Fintype κ]
variable {b : D.S ⟶ᵢ fixed ι} {b' : D.S ⟶ᵢ fixed κ}

lemma map_blocks_mask (ht : T.Rat) {s : Set ι} {s' : Set κ}
    (h : ∀ σ x y g, (T σ).coeff x y g ≠ 0 → ★(b y ∈ s) → ★(b' x ∈ s')) :
    (P.act T).map ((P.specAction.blocks b).mask s) ≤
      (P.specAction.blocks b').mask s' := by
  refine Split.act_map_le ?_ ht fun σ =>
    P.specAction.map_blocks_mask (ht σ) (h σ)
  rw [SpecAction.blocks_mask, ← Hom.map_top]
  exact P.split_top.map (D.rat_lift (rat_blocks ..))

end OAI.NumberTheory.ShaFiniteness.BAction
