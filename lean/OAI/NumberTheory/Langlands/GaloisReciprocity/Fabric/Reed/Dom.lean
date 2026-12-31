module

import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.ScoreAlgebra
public import OAI.NumberTheory.Langlands.ScoreSpace

/-!
# Score domination along a sup map
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

variable {L M : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]

def Dom (f : L → M) (X : Score2 L) (Y : Score2 M) : Prop :=
  ∀ t, f (X.ge t) ≤ Y.ge t

variable {f : L → M} {X X' : Score2 L} {Y Y' : Score2 M}

theorem Dom.add (h : Dom f X Y) (h' : Dom f X' Y')
    (mono : Monotone f) (map : ∀ {ι : Type} (p : ι → L), f (⨆ i, p i) = ⨆ i, f (p i)) :
    Dom f (X + X') (Y + Y') := by
  intro t
  rw [(Y + Y').ge_eq_iInf_gt]
  refine le_iInf₂ fun s hs => le_trans (mono ((X + X').ge_le_gt hs)) ?_
  rw [Score2.toScore_add, Score2.toScore_add, Score.gt_add, Score.gt_add]
  rw [iSup_subtype', map]
  refine iSup_le fun ⟨p,hp⟩ => le_iSup₂_of_le p hp ?_
  exact le_inf ((mono inf_le_left).trans (h _)) ((mono inf_le_right).trans (h' _))

theorem Dom.addConst (h : Dom f X Y) (c : ℝ) : Dom f (X.addConst c) (Y.addConst c) := by
  intro t
  rw [Score2.toScore_addConst, Score2.toScore_addConst, Score.ge_addConst, Score.ge_addConst]
  exact h _

theorem Dom.scale (h : Dom f X Y) (hb : f ⊥ = ⊥) {c : ℝ} (hc : 0 ≤ c) :
    Dom f (X.scale c) (Y.scale c) := by
  intro t
  rw [Score2.toScore_scale, Score2.toScore_scale]
  rcases hc.eq_or_lt with e|e
  · rw [← e, Score.scale_zero, Score.scale_zero]
    change f (if t ≤ 0 then ⊤ else ⊥) ≤ (if t ≤ 0 then ⊤ else ⊥)
    split
    · exact le_top
    · exact hb.le
  rw [Score.ge_scale _ e, Score.ge_scale _ e]
  exact h _

def Fixes (e : L ≃o L) (X : Score2 L) : Prop :=
  ∀ t, e (X.ge t) = X.ge t

variable {e : L ≃o L}

omit [CutOK L] in
theorem fixes_iff : Fixes e X ↔ Dom e X X ∧ Dom e.symm X X := by
  simp only [Fixes, Dom, e.symm_apply_le, ← forall_and, le_antisymm_iff]

theorem Fixes.add (h : Fixes e X) (h' : Fixes e X') : Fixes e (X + X') := by
  rw [fixes_iff] at *
  exact ⟨h.1.add h'.1 e.monotone (fun p => e.map_iSup p),
    h.2.add h'.2 e.symm.monotone (fun p => e.symm.map_iSup p)⟩

theorem Fixes.addConst (h : Fixes e X) (c : ℝ) : Fixes e (X.addConst c) := by
  rw [fixes_iff] at *
  exact ⟨h.1.addConst c, h.2.addConst c⟩

theorem Fixes.scale (h : Fixes e X) {c : ℝ} (hc : 0 ≤ c) : Fixes e (X.scale c) := by
  rw [fixes_iff] at *
  exact ⟨h.1.scale (map_bot e) hc, h.2.scale (map_bot e.symm) hc⟩

theorem Fixes.zero (e : L ≃o L) : Fixes e 0 := by
  intro t
  change e (if t ≤ 0 then ⊤ else ⊥) = (if t ≤ 0 then ⊤ else ⊥)
  split
  · exact map_top e
  · exact map_bot e

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
