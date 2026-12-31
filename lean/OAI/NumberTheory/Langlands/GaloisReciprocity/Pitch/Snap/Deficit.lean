module

public import OAI.NumberTheory.Langlands.RankedBasic
import Mathlib.Tactic.Linarith

/-!
# A cut version of chamber:L8 grading gains

We only need one-level defects: given y and two complementary cuts H,K,
the rank of y not accounted for by meeting H and K. Integrating recovers
the opposed-pair Busemann sum.

Comparing doubled apertures at different pitches uses only:
* inclusions (H,K compatible exactly, y within e in rank);
* peeled quotient estimates for a two-pitch profile; quotient
  **upper** estimates on a meet and a join suffice.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

variable {L : Type} [CompleteLattice L] [Ranked L]

structure Snap (L : Type) where
  all : L
  y : L
  tag : Bool → L

namespace Snap
variable {A B X Y : Snap L}

def meet (A : Snap L) (t : Bool) := A.y ⊓ A.tag t

def join (A : Snap L) (t : Bool) := A.y ⊔ A.tag t

def loss (A : Snap L) : ℝ :=
  rk A.y - rk (A.meet false) - rk (A.meet true)

structure Good (A : Snap L) : Prop where
  y_le : A.y ≤ A.all
  pair_inf : A.tag false ⊓ A.tag true = ⊥
  pair_sup : A.tag false ⊔ A.tag true = A.all

/-- Inclusion. -/
structure Crop (e : ℝ) (A X : Snap L) : Prop where
  left : A.Good
  right : X.Good
  sub : A.all ≤ X.all
  tag : ∀ t, A.tag t ≤ X.tag t
  miss : rdist A.y (X.y ⊓ A.all) ≤ e

/-- Peel X=A+B modulo A. -/
structure Peel (e : ℝ) (A B X : Snap L) : Prop extends Crop e A X where
  valid : B.Good
  total : rk X.all = rk A.all + rk B.all
  amt : rk X.y = rk A.y + rk B.y
  small : ∀ t,
    rk ((A.all ⊔ X.y) ⊓ (A.all ⊔ X.tag t)) ≤ rk A.all + rk (B.meet t)
  large : ∀ t, rk (A.all ⊔ X.join t) ≤ rk A.all + rk (B.join t)

/-
No assumption in Peel about additivity *separately* of tag ranks;
in comparing losses we only need the sum.
-/

private theorem ginf (x y z w : L) :
    gap (x ⊓ y) (z ⊓ w) ≤ gap x z + gap y w :=
  (le_add_of_nonneg_left (gap_nonneg _ _)).trans (gap_sup_add_gap_inf x y z w)

private theorem gsup (x y z w : L) :
    gap (x ⊔ y) (z ⊔ w) ≤ gap x z + gap y w :=
  (le_add_of_nonneg_right (gap_nonneg _ _)).trans (gap_sup_add_gap_inf x y z w)

private theorem lower_rank (x y : L) : rk x - rk y ≤ gap x y :=
  sub_le_sub le_rfl (rk_mono inf_le_right)

omit [Ranked L] in
theorem Good.tag_le (h : A.Good) (t) : A.tag t ≤ A.all := by
  rw [← h.pair_sup]
  cases t
  exact le_sup_left
  exact le_sup_right

omit [Ranked L] in
theorem Good.join_le (h : A.Good) (t) : A.join t ≤ A.all :=
  sup_le h.y_le (h.tag_le t)

variable {e : ℝ}

namespace Crop
variable (h : Crop e A X)
include h

theorem nonneg : 0 ≤ e := (rdist_nonneg ..).trans h.miss

theorem y_gap : gap A.y X.y ≤ e :=
  (gap_anti_right inf_le_left _).trans ((gap_le_rdist ..).trans h.miss)

theorem join_gap (t) : gap (A.join t) (X.join t) ≤ e := by
  simpa [join,gap_eq_zero.mpr (h.tag t)] using
    (gsup A.y (A.tag t) X.y (X.tag t)).trans (add_le_add h.y_gap le_rfl)

theorem loss_upper :
    X.loss ≤ A.loss + (rk X.all - rk A.all) + 3*e := by
  have bump (t) : rk (A.meet t) - rk (X.meet t) ≤ e :=
    ((lower_rank _ _).trans (ginf _ _ _ _)).trans
      (by rw [gap_eq_zero.mpr (h.tag t), add_zero]; exact h.y_gap)
  have bot := gap_mono_left h.right.y_le A.all
  unfold gap at bot
  rw [inf_eq_right.mpr h.sub] at bot
  unfold loss
  linarith only [bot, bump false, bump true,
    (abs_le.mp ((abs_rk_sub_le_rdist ..).trans h.miss)).1]

theorem touched (t) :
    rk (A.join t) - rk ((X.join t) ⊓ A.all) ≤ e := by
  apply (lower_rank _ _).trans
  simpa only [inf_eq_left.mpr (h.left.join_le t), gap_self, add_zero] using
    (ginf (A.join t) A.all (X.join t) A.all).trans (add_le_add (h.join_gap t) le_rfl)

end Crop

variable [CutOK L]

theorem Good.tag_sum (h : A.Good) :
    rk (A.tag false) + rk (A.tag true) = rk A.all := by
  rw [← rk_sup_add_rk_inf, h.pair_sup,h.pair_inf,rk_bot,add_zero]

theorem Good.loss_join (h : A.Good) :
    A.loss = rk (A.join false) + rk (A.join true) - rk A.y - rk A.all := by
  unfold loss meet join
  linarith only [h.tag_sum, rk_sup_add_rk_inf A.y (A.tag false),rk_sup_add_rk_inf A.y (A.tag true)]

theorem Good.nonneg (h : A.Good) : 0 ≤ A.loss := by
  have hi : A.meet false ⊓ A.meet true = ⊥ :=
    le_bot_iff.mp ((inf_le_inf inf_le_right inf_le_right).trans (le_of_eq h.pair_inf))
  have hs : A.meet false ⊔ A.meet true ≤ A.y :=
    sup_le inf_le_left inf_le_left
  unfold loss
  linarith only [rk_mono hs, rk_sup_add_rk_inf (A.meet false) (A.meet true),
    show rk (A.meet false ⊓ A.meet true) = 0 by rw [hi,rk_bot]]

namespace Crop
variable (h : Crop e A X)
include h


theorem loss_lower : A.loss ≤ X.loss + 3*e := by
  have full : X.all ≤ (A.all ⊔ X.join false) ⊔ (A.all ⊔ X.join true) := by
    rw [← h.right.pair_sup]
    exact sup_le_sup (le_sup_right.trans le_sup_right) (le_sup_right.trans le_sup_right)
  have stay : A.all ⊔ X.y ≤ (A.all ⊔ X.join false) ⊓ (A.all ⊔ X.join true) :=
    le_inf (sup_le_sup le_rfl le_sup_left) (sup_le_sup le_rfl le_sup_left)
  have big := add_le_add (rk_mono full) (rk_mono stay)
  rw [rk_sup_add_rk_inf,sup_comm A.all,sup_comm A.all,sup_comm A.all] at big
  rw [h.left.loss_join,h.right.loss_join]
  linarith only [
    (abs_le.mp ((abs_rk_sub_le_rdist ..).trans h.miss)).1, h.touched false,h.touched true,
    big, rk_sup_add_rk_inf X.y A.all,rk_sup_add_rk_inf (X.join false) A.all,
    rk_sup_add_rk_inf (X.join true) A.all]

end Crop

/-- Change in the two joint cuts on restricting X to A.
The gain for grading X by A can be seen here. -/
def change (A X : Snap L) :=
  rk (X.join false ⊓ A.all) + rk (X.join true ⊓ A.all)
    - rk (A.join false) - rk (A.join true)

omit [CutOK L] in
theorem Crop.change_le (h : Crop e X Y) (A : Snap L) :
    A.change X ≤ A.change Y + 2*e := by
  have bump (t) :
      rk (X.join t ⊓ A.all) - rk (Y.join t ⊓ A.all) ≤ e :=
    ((lower_rank _ _).trans (ginf _ _ _ _)).trans (by rw [gap_self,add_zero]; exact h.join_gap t)
  unfold change
  linarith only [bump true,bump false]

namespace Peel
variable (h : Peel e A B X)
include h

theorem change_upper : X.loss - A.loss - B.loss ≤ A.change X := by
  have b := add_le_add (h.large false) (h.large true)
  rw [sup_comm A.all, sup_comm A.all] at b
  unfold change
  rw [h.left.loss_join,h.right.loss_join,h.valid.loss_join]
  linarith only [h.total,h.amt,b,rk_sup_add_rk_inf (X.join false) A.all,
    rk_sup_add_rk_inf (X.join true) A.all]

private theorem large_sum :
    2*rk A.all + rk (B.join false) + rk (B.join true) ≤
      rk (X.join false ⊔ A.all) + rk (X.join true ⊔ A.all) + 2*e := by
  have sy : rk B.y + rk A.all ≤ rk (A.all ⊔ X.y) + e := by
    rw [sup_comm]
    linarith only [h.amt, (abs_le.mp ((abs_rk_sub_le_rdist ..).trans h.miss)).1,
      rk_sup_add_rk_inf X.y A.all]

  have q (t) : rk (B.join t) + rk (A.all ⊔ X.tag t) ≤
      rk (X.join t ⊔ A.all) + rk (B.tag t) + e := by
    have r := rk_sup_add_rk_inf (A.all ⊔ X.y) (A.all ⊔ X.tag t)
    rw [sup_sup_sup_comm, sup_idem,sup_comm A.all (X.y ⊔ _)] at r
    have s := h.small t
    unfold meet at s
    unfold join
    linarith only [r, s, sy, rk_sup_add_rk_inf B.y (B.tag t)]
  have labels : X.all ≤ (A.all ⊔ X.tag false) ⊔ (A.all ⊔ X.tag true) := by
    rw [← h.right.pair_sup]; exact sup_le_sup le_sup_right le_sup_right
  have meet_le : A.all ≤ (A.all ⊔ X.tag false) ⊓ (A.all ⊔ X.tag true) :=
    le_inf le_sup_left le_sup_left
  have pack := add_le_add (rk_mono labels) (rk_mono meet_le)
  rw [rk_sup_add_rk_inf,h.total] at pack
  linarith only [h.valid.tag_sum, pack, q true, q false]

theorem change_lower : A.change X ≤ X.loss - A.loss - B.loss + 2*e := by
  unfold change
  rw [h.left.loss_join,h.right.loss_join,h.valid.loss_join]
  linarith only [h.total,h.amt, h.large_sum, rk_sup_add_rk_inf (X.join false) A.all,
    rk_sup_add_rk_inf (X.join true) A.all]

theorem bound : A.loss + B.loss ≤ X.loss + 4*e := by
  have b := h.change_lower
  unfold change at b
  linarith only [b, h.toCrop.touched false,h.toCrop.touched true]

end Peel

theorem dominance {Z : Snap L} (hx : Peel e A A X) (hy : Peel e B B Y)
    (hab : Peel e A B Z) (hba : Peel e B A Z)
    (sub : Crop e X Z) (sup : Crop e Z Y) :
    X.loss - 2*A.loss ≤ Y.loss - 2*B.loss + 8*e := by
  linarith only [hx.change_upper,hy.change_lower,hab.change_lower,hba.change_upper,
    sub.change_le A,sup.change_le B]

end Snap
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
