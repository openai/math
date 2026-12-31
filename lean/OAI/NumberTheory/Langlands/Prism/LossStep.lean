module

public import OAI.NumberTheory.Langlands.Prism.Loss
public import OAI.Combinatorics.Langlands.Bump
import Mathlib.Tactic.Linarith

/-!
# Increment of addition loss

Single-coordinate increases. We distinguish two assumptions, phrased here
with `s` the pre-increment generic sum, `u` the piece being enlarged, `v` its new
value:
1. Bare `Bump` (`u ≤ v`, rest unchanged). The deficit increment is bounded
   above by the overlap of `s` and `v`.
2. Also `s ⊓ v = u` (automatic for independent pieces). The deficit increment
   is also nonnegative and increasing in window length. At infinity it's exactly
   the excess of `s` and `v`, via a saturation inequality on two stacked windows.

-/

@[expose] public section

noncomputable section

open OAI.Combinatorics.Langlands

namespace OAI.NumberTheory.Langlands.Prism

open Langlands

open Filter Topology

variable {X : Type*} [Lattice X] [Ranked X] [BT X] [RankCC X] {o : X}
  {L : Type*} [CompleteLattice L] [Ranked L] (R : Prism L o)
  {ι : Type*} {i : ι} {x y : ι → L}

lemma added_bump (w : PosReal) (h : Bump i x y) :
    R.added w x ⊔ R.rect w (y i) = R.added w y :=
  (h.map (fun _ => R.rect w) (fun _ _ _ h => R.rect_mono w h)).join

lemma deficit_bump (w : PosReal) (h : Bump i x y) :
    R.deficit w y - R.deficit w x =
      w * (rk (R.added w x ⊓ R.rect w (y i)) - rk ((⨆ j, x j) ⊓ y i)) := by
  rw [deficit, deficit, ← mul_sub, ← R.added_bump w h, ← h.join]
  congr 1
  have ha := rk_sup_add_rk_inf (R.added w x) (R.rect w (y i))
  rw [rk_rect] at ha
  linarith only [ha, rk_sup_add_rk_inf (⨆ j, x j) (y i)]

lemma deficit_bump_le (w : PosReal) (h : Bump i x y) :
    R.deficit w y - R.deficit w x ≤ R.overlap w (⨆ j, x j) (y i) := by
  rw [R.deficit_bump w h]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right
    (rk_mono (inf_le_inf (R.added_le ..) le_rfl)) _) w.property.le

lemma deficit_bump_nonneg (w : PosReal) (h : Bump i x y)
    (hm : (⨆ j, x j) ⊓ y i = x i) :
    0 ≤ R.deficit w y - R.deficit w x := by
  rw [R.deficit_bump w h, hm, ← R.rk_rect w (x i)]
  exact mul_nonneg w.property.le (sub_nonneg.mpr (rk_mono (le_inf
    (R.rect_le_added ..) (R.rect_mono w (h.le i)))))

private lemma deficit_bump_lower {u w : PosReal} (hu : u ≤ w) (h : Bump i x y)
    (hm : (⨆ j, x j) ⊓ y i = x i) :
    u * (rk (BTWin.layer 0 u (R.added w x) ⊓ R.rect u (y i)) - rk (x i)) ≤
      R.deficit w y - R.deficit w x := by
  rw [R.deficit_bump w h, hm]
  have hx : R.rect w (x i) ≤ R.added w x ⊓ R.rect w (y i) :=
    le_inf (R.rect_le_added ..) (R.rect_mono w (h.le i))
  have hlen := BTWin.layer_len_bound (Fits.start hu) hx
  rwa [BTWin.layer_zero_inf, R.layer_rect (Fits.start hu), R.layer_rect (Fits.start hu),
    rk_rect, rk_rect] at hlen

lemma deficit_bump_mono (h : Bump i x y) (hm : (⨆ j, x j) ⊓ y i = x i) :
    Monotone (fun w => R.deficit w y - R.deficit w x) := by
  intro u w hu
  apply le_trans _ (R.deficit_bump_lower hu h hm)
  dsimp only
  rw [R.deficit_bump u h, hm]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right
    (rk_mono (inf_le_inf (R.added_le_layer (Fits.start hu) _) le_rfl)) _) u.property.le

/-- Saturation by stacking windows. -/
lemma deficit_bump_stack (u v : PosReal) (h : Bump i x y)
    (hm : (⨆ j, x j) ⊓ y i = x i) :
    R.deficit v x + R.overlap u (⨆ j, x j) (y i) ≤ R.deficit (u + v) y := by
  have hu : u ≤ u + v := le_add_of_nonneg_right v.property.le
  let p := BTWin.layer 0 u (R.added (u + v) x)
  have hl : p ≤ R.rect u (⨆ j, x j) :=
    (BTWin.layer_mono' _ _ (R.added_le ..)).trans_eq (R.layer_rect (Fits.start hu) _)
  let b := R.rect u (y i)
  have hk : rk (R.rect u (⨆ j, x j) ⊓ b) - rk (p ⊓ b) ≤ rk (⨆ j, x j) - rk p := by
    have hv := rk_sup_add_rk_inf (R.rect u (⨆ j, x j)) b
    rw [rk_rect] at hv
    linarith only [hv, rk_sup_add_rk_inf p b, rk_mono (sup_le_sup hl (le_refl b))]
  have hp : u * (rk (⨆ j, x j) - rk p) = R.deficit (u + v) x - R.deficit v x :=
    R.prefix_added_deficit rfl x
  rw [overlap, hm]
  dsimp only [b, p] at hk hp
  linarith only [mul_le_mul_of_nonneg_left hk u.property.le, hp, R.deficit_bump_lower hu h hm]

variable {R}

lemma FiniteLoss.prev_bump (hy : R.FiniteLoss y) (h : Bump i x y)
    (hm : (⨆ j, x j) ⊓ y i = x i) : R.FiniteLoss x :=
  finiteLoss_of_bound fun w => (sub_nonneg.mp (R.deficit_bump_nonneg w h hm)).trans (hy.deficit_le w)

lemma FiniteLoss.overlap_bump_le (hy : R.FiniteLoss y) (h : Bump i x y)
    (hm : (⨆ j, x j) ⊓ y i = x i) (u : PosReal) :
    R.overlap u (⨆ j, x j) (y i) ≤ R.loss y - R.loss x := by
  rw [le_sub_iff_add_le', ← le_sub_iff_add_le]
  exact loss_le fun v => le_sub_iff_add_le.mpr ((R.deficit_bump_stack u v h hm).trans (hy.deficit_le _))

lemma FiniteLoss.acute_bump (hy : R.FiniteLoss y) (h : Bump i x y)
    (hm : (⨆ j, x j) ⊓ y i = x i) : R.Acute (⨆ j, x j) (y i) :=
  acute_of_bound (hy.overlap_bump_le h hm)

lemma FiniteLoss.loss_bump (hy : R.FiniteLoss y) (h : Bump i x y)
    (hm : (⨆ j, x j) ⊓ y i = x i) :
    R.loss y - R.loss x = R.excess (⨆ j, x j) (y i) := by
  refine le_antisymm (sub_le_iff_le_add.mpr ?_) (excess_le (hy.overlap_bump_le h hm))
  exact loss_le fun w => (sub_le_iff_le_add.mp (R.deficit_bump_le w h)).trans
    (add_le_add ((hy.acute_bump h hm).overlap_le w) ((hy.prev_bump h hm).deficit_le w))

lemma FiniteLoss.next_bump (hx : R.FiniteLoss x) (h : Bump i x y)
    (ha : R.Acute (⨆ j, x j) (y i)) : R.FiniteLoss y :=
  finiteLoss_of_bound fun w => (sub_le_iff_le_add.mp (R.deficit_bump_le w h)).trans
    (add_le_add (ha.overlap_le w) (hx.deficit_le w))

lemma Proper.loss_bump (hy : R.Proper y) (h : Bump i x y) :
    R.loss y - R.loss x = R.excess (⨆ j, x j) (y i) :=
  hy.finiteLoss.loss_bump h (hy.indep.meet_single h.le i)

lemma Proper.acute_bump (hy : R.Proper y) (h : Bump i x y) :
    R.Acute (⨆ j, x j) (y i) :=
  hy.finiteLoss.acute_bump h (hy.indep.meet_single h.le i)

variable [Finite ι]

lemma deficit_sub_mono (R : Prism L o) (hy : iSupIndep y) (h : x ≤ y) :
    Monotone (fun w => R.deficit w y - R.deficit w x) := by
  intro v w hv
  refine Bump.walk h (fun z =>
    R.deficit v z - R.deficit v x ≤ R.deficit w z - R.deficit w x) (by simp) ?_
  intro i u t _ ht hb _ _ _ ih
  have hsub := R.deficit_bump_mono hb ((hy.mono (ht.right h)).meet_single hb.le i) hv
  linarith only [ih, hsub]

variable [CutOK L]

lemma Proper.tail_le (hy : R.Proper y) (h : x ≤ y) (w : PosReal) :
    R.loss x - R.deficit w x ≤ R.loss y - R.deficit w y := by
  suffices R.deficit w y - R.deficit w x ≤ R.loss y - R.loss x by linarith only [this]
  exact ge_of_tendsto (hy.tendsto.sub (hy.mono h).tendsto)
    (eventually_atTop.mpr ⟨w, fun _ hv => R.deficit_sub_mono hy.indep h hv⟩)

lemma Proper.deficit_eq (hy : R.Proper y) (h : x ≤ y) {w : PosReal}
    (hw : R.deficit w y = R.loss y) :
    R.deficit w x = R.loss x := by
  linarith only [(hy.mono h).deficit_le w, hy.tail_le h w, hw]

end OAI.NumberTheory.Langlands.Prism

/-!
## Splitting an excess

If `a ⊓ b ≤ s ≤ a`, the excess for `(a,b)` is the sum of
those for `(s,b)` and `(a,s⊔b)`. Also, two-window versions.
-/

namespace OAI.NumberTheory.Langlands.Prism

open Filter Topology

variable {X : Type*} [Lattice X] [Ranked X] [BT X] [RankCC X] {o : X}
  {L : Type*} [CompleteLattice L] [Ranked L] (R : Prism L o)

/-- A pair indexed by booleans. -/
def duo {L : Type*} (a b : L) (i : Bool) : L := cond i a b

omit [Ranked L] in
lemma iSup_duo (a b : L) : (⨆ i, duo a b i) = a ⊔ b :=
  iSup_bool_eq

lemma added_duo (w : PosReal) (a b : L) :
    R.added w (duo a b) = R.rect w a ⊔ R.rect w b :=
  iSup_bool_eq

lemma deficit_duo (w : PosReal) (a b : L) :
    R.deficit w (duo a b) = R.overlap w a b := by
  rw [deficit, added_duo, iSup_duo, overlap_eq]

lemma loss_duo (a b : L) : R.loss (duo a b) = R.excess a b := by
  simp only [loss, deficit_duo, excess]

lemma finiteLoss_duo (a b : L) : R.FiniteLoss (duo a b) ↔ R.Acute a b := by
  simp only [FiniteLoss, deficit_duo, Acute]

variable {a b s : L}

omit [Ranked L] in
private lemma bump (h : s ≤ a) (b : L) : Bump true (duo s b) (duo a b) :=
  ⟨by rintro (_ | _); exact le_refl b; exact h,
    by rintro (_ | _) hi; rfl; exact (hi rfl).elim⟩

private lemma meet (ha : a ⊓ b ≤ s) (hb : s ≤ a) :
    (⨆ i, duo s b i) ⊓ duo a b true = duo s b true := by
  rw [iSup_duo]
  change (s ⊔ b) ⊓ a = s
  rw [sup_inf_assoc_of_le _ hb, inf_comm b, sup_eq_left.mpr ha]

lemma overlap_split_le (hb : s ≤ a) (b : L) (w : PosReal) :
    R.overlap w a b ≤ R.overlap w s b + R.overlap w a (s ⊔ b) := by
  rw [overlap_comm _ _ a (s ⊔ b), ← sub_le_iff_le_add']
  simpa only [deficit_duo, iSup_duo] using! R.deficit_bump_le w (bump hb b)

lemma overlap_split_stack (ha : a ⊓ b ≤ s) (hb : s ≤ a) (u v : PosReal) :
    R.overlap u s b + R.overlap v a (s ⊔ b) ≤ R.overlap (u + v) a b := by
  rw [R.overlap_comm v, add_comm u v]
  simpa only [deficit_duo, iSup_duo] using!
    R.deficit_bump_stack v u (bump hb b) (meet ha hb)

lemma acute_split_iff (ha : a ⊓ b ≤ s) (hb : s ≤ a) :
    R.Acute a b ↔ R.Acute s b ∧ R.Acute a (s ⊔ b) := by
  rw [← finiteLoss_duo, ← finiteLoss_duo R s b]
  constructor
  · intro h
    refine ⟨h.prev_bump (bump hb b) (meet ha hb), ?_⟩
    simpa only [iSup_duo] using! (h.acute_bump (bump hb b) (meet ha hb)).symm
  · rintro ⟨h, h'⟩
    exact h.next_bump (bump hb b) (by rw [iSup_duo]; exact h'.symm)

lemma Acute.excess_split {R : Prism L o} (h : R.Acute a b)
    (ha : a ⊓ b ≤ s) (hb : s ≤ a) :
    R.excess a b = R.excess s b + R.excess a (s ⊔ b) := by
  rw [← sub_eq_iff_eq_add', R.excess_comm a (s ⊔ b)]
  simpa only [loss_duo, iSup_duo] using!
    ((R.finiteLoss_duo ..).mpr h).loss_bump (bump hb b) (meet ha hb)

end OAI.NumberTheory.Langlands.Prism
