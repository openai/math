module

public import OAI.NumberTheory.Langlands.IndepPair.ScoreTensor

/-!
# A moving cut driven by an independent score

Read a monotone family of cuts `x` at a passive score `F`. Used for the
winding construction, with an active tape on the **left** and marker
on the **right**.

This file gives order-theoretic facts; for the key rank integral formula,
see the interface with rectangle readers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.IndepPair

variable {L M N : Type*}
  [CompleteLattice L] [Ranked L]
  [CompleteLattice M] [Ranked M]
  [CompleteLattice N] [Ranked N]
  (P : IndepPair L M N)

/-- Cut `x(F)` in the joint lattice; intended for monotone `x`. -/
def wound (x : ℝ → L) (F : Score M) : N :=
  ⨆ t : ℝ, P.rect (x t) (F.ge t)

lemma rect_le_wound (x : ℝ → L) (F : Score M) (t : ℝ) :
    P.rect (x t) (F.ge t) ≤ P.wound x F :=
  le_iSup (fun t => P.rect (x t) (F.ge t)) t

lemma wound_le {x : ℝ → L} {F : Score M} {z : N}
    (h : ∀ t, P.rect (x t) (F.ge t) ≤ z) : P.wound x F ≤ z :=
  iSup_le h

lemma wound_mono {x y : ℝ → L} {F G : Score M} (h : x ≤ y) (h' : F ≤ G) :
    P.wound x F ≤ P.wound y G :=
  iSup_mono fun t => P.rect_mono (h t) (h' t)

lemma wound_le_left {x : ℝ → L} {a : L} (F : Score M) (h : ∀ t, x t ≤ a) :
    P.wound x F ≤ P.left a :=
  iSup_le fun _ => inf_le_of_left_le (OrderHomClass.monotone _ (h _))

lemma wound_sup_family (x y : ℝ → L) (F : Score M) :
    P.wound (fun t => x t ⊔ y t) F = P.wound x F ⊔ P.wound y F := by
  simp only [wound, sup_rect, iSup_sup_eq]

lemma wound_constant_score {x : ℝ → L} (hx : Monotone x) (c : ℝ) :
    P.wound x (Score.constant c) = P.left (x c) := by
  apply le_antisymm
  · refine P.wound_le fun t => ?_
    rw [Score.ge_constant]
    split
    · rename_i h
      rw [rect_top]
      exact OrderHomClass.monotone _ (hx h)
    simp
  · simpa using P.rect_le_wound x (Score.constant c) c

lemma map_wound [CutOK M] [CutOK N] (x : ℝ → L) (F : Score M)
    {L' M' N' : Type*}
    [CompleteLattice L'] [Ranked L']
    [CompleteLattice M'] [Ranked M'] [CutOK M']
    [CompleteLattice N'] [Ranked N']
    (Q : IndepPair L' M' N')
    (f : L → L') (g : RankHom M M') (k : RankHom N N')
    (hk : ∀ a b, k (P.rect a b) = Q.rect (f a) (g b)) :
    k (P.wound x F) = Q.wound (fun t => f (x t)) (g.mapScore F) := by
  rw [wound, k.map_iSup]
  exact iSup_congr fun _ => hk _ _

lemma wound_sup_score [CutOK M] (x : ℝ → L) (F G : Score M) :
    P.wound x (F ⊔ G) = P.wound x F ⊔ P.wound x G := by
  simp only [wound, Score.ge_sup, rect_sup, iSup_sup_eq]

variable [CutOK L] [CutOK M]

lemma wound_iSup_family {ι : Sort*} (x : ι → ℝ → L) (F : Score M) :
    P.wound (fun t => ⨆ i, x i t) F = ⨆ i, P.wound (x i) F := by
  simp only [wound, iSup_rect]
  exact iSup_comm

@[simp] lemma wound_const (a : L) (F : Score M) :
    P.wound (fun _ => a) F = P.left a := by
  rw [wound, ← rect_iSup, F.iSup_ge_eq_top, rect_top]

lemma wound_gt {x : ℝ → L} (hx : ∀ t, x t = ⨆ s, ⨆ (_ : s < t), x s) (F : Score M) :
    P.wound x F = ⨆ t, P.rect (x t) (F.gt t) := by
  refine le_antisymm (P.wound_le fun t => ?_)
    (iSup_mono fun t => P.rect_mono le_rfl (F.gt_le_ge t))
  rw [hx t, iSup_rect]
  refine iSup_le fun s => ?_
  rw [iSup_rect]
  exact iSup_le fun h => le_iSup_of_le s (P.rect_mono le_rfl (F.ge_le_gt h))

lemma gt_tensor_eq_wound [CutOK N] (A : Score L) (F : Score M) (t : ℝ) :
    (P.tensor A F).gt t = P.wound (fun s => A.gt (t - s)) F :=
  P.gt_tensor_left A F t

end OAI.NumberTheory.Langlands.IndepPair
