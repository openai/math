module

public import OAI.NumberTheory.Langlands.BerthPPRank
public import OAI.NumberTheory.Langlands.Obs.Metric
public import OAI.NumberTheory.Langlands.ObsBasic
import OAI.NumberTheory.Langlands.AcBasic
import Mathlib.Tactic.LinearCombination

/-!
A relation can lose domain when specializing. We charge a post-specialization
domain deficit. In particular, any finite construction by composition or
addition of relations has deficit at most the sum of its input deficits.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Obs

open scoped Ac

variable {C : Ac} {S U : RankPP C} (o : Obs S U) {X Y Z V W : C}

/-- Missing domain, measured in special-fiber lengths. -/
def deficit (R : S.pred (bip X Y)) : ℝ :=
  gap ⊤ (U.dom (o.sp R))

theorem deficit_eq (R : S.pred (bip X Y)) :
    o.deficit R = rk (⊤ : U.pred X) - rk (U.dom (o.sp R)) := by simp [deficit, gap]

theorem deficit_nonneg (R : S.pred (bip X Y)) : 0 ≤ o.deficit R := gap_nonneg ..
theorem deficit_anti : Antitone (o.deficit (X := X) (Y := Y)) :=
  fun _ _ h => gap_anti_right (U.dom_mono (o.mono h)) _

theorem deficit_fat (R : S.pred (bip X Y)) (p) :
    o.deficit (S.fat R p) ≤ o.deficit R :=
  o.deficit_anti (S.le_fat ..)

theorem sp_feed_le (R : S.pred (bip X Y)) (f : Mor (bip X Y) V) (T : S.pred (bip V Z)) :
    o.sp (S.feed R f T) ≤ U.feed (o.sp R) f (o.sp T) := by
  unfold RawPP.feed
  exact (o.sp_inf_le ..).trans (inf_le_inf (o.sp_pre_le ..) (o.sp_pre_le ..))

private theorem feed_bound (R : U.pred (bip X Y)) (f : Mor (bip X Y) V)
    (T : U.pred (bip V Z)) (Q) (h : Q ≤ U.feed R f T) :
    rk Q ≤ rk (U.mulVal T) + rk (U.mulVal R) + rk (U.dom (U.dom Q)) := by
  have hv : U.mulVal Q ≤ U.mulVal T := (U.mulVal_mono h).trans_eq (U.mulVal_feed ..)
  have hd : U.dom Q ≤ R := (U.dom_mono h).trans (by rw [U.dom_feed]; exact inf_le_left)
  rw [← U.rk_mulVal_add_dom, ← U.rk_mulVal_add_dom (U.dom Q), add_assoc]
  exact add_le_add (rk_mono hv) (add_le_add (rk_mono (U.mulVal_mono hd)) le_rfl)

private theorem deficit_serve (R : S.pred (bip X Y)) (f : Mor (bip X Y) V)
    (T : S.pred (bip V Z)) (g : Mor (bip (bip X Y) Z) W) :
    o.deficit (S.map (bip.lift (bip.fst ≫ₐ bip.fst) g) (S.feed R f T)) ≤
      o.deficit R + (o.scale * rk (S.dom T) - rk (U.dom (o.sp T))) +
        o.scale * gap (S.map f R) (S.dom T) := by
  let Q := o.sp (S.feed R f T)
  have h := feed_bound _ _ _ _ (o.sp_feed_le R f T)
  rw [o.rk_sp, S.rk_feed] at h
  let k : Mor _ (bip X W) := bip.lift (bip.fst ≫ₐ bip.fst) g
  have eq : U.dom (U.map k Q) = U.dom (U.dom Q) := by
    simp [k, RawPP.dom, ← U.map_seq]
  have he := U.dom_mono (o.le_sp_map k (S.feed R f T))
  rw [eq] at he
  rw [o.deficit_eq, o.deficit_eq]
  linear_combination h + rk_mono he +
    ((U.rk_mulVal_add_dom (o.sp R)).trans (o.rk_sp R)) +
    ((U.rk_mulVal_add_dom (o.sp T)).trans (o.rk_sp T)) -
    o.scale * S.rk_mulVal_add_dom T

theorem rk_top (X : C) :
    rk (⊤ : U.pred X) = o.scale * rk (⊤ : S.pred X) := by
  rw [← o.rk_sp, o.sp_top]

private theorem deficit_serve' (R : S.pred (bip X Y)) (f : Mor (bip X Y) V)
    (T : S.pred (bip V Z)) (g : Mor (bip (bip X Y) Z) W) :
    o.deficit (S.map (bip.lift (bip.fst ≫ₐ bip.fst) g) (S.feed R f T)) ≤
      o.deficit R + o.deficit T := by
  apply (deficit_serve ..).trans
  rw [o.deficit_eq T, o.rk_top]
  have h := gap_mono_left (le_top (a := S.map f R)) (S.dom T)
  rw [gap, gap, top_inf_eq] at h
  unfold gap
  linear_combination mul_le_mul_of_nonneg_left h o.nonneg

theorem deficit_seq (R : S.pred (bip X Y)) (T : S.pred (bip Y Z)) :
    o.deficit (S.seq R T) ≤ o.deficit R + o.deficit T :=
  deficit_serve' o R bip.snd T bip.snd

theorem deficit_plus (R T : S.pred (bip X Y)) :
    o.deficit (S.plus R T) ≤ o.deficit R + o.deficit T :=
  deficit_serve' o R bip.fst T ((bip.fst ≫ₐ bip.snd) + bip.snd)

/-- Sharper bound charging just the generic failure of containment of range in
domain, and the *drop* in domain upon specialization. -/
theorem deficit_seq' (R : S.pred (bip X Y)) (T : S.pred (bip Y Z)) :
    o.deficit (S.seq R T) ≤
      o.deficit R + (o.scale * rk (S.dom T) - rk (U.dom (o.sp T))) +
        o.scale * gap (S.ran R) (S.dom T) :=
  deficit_serve o R bip.snd T bip.snd

theorem sp_rev (R : S.pred (bip X Y)) :
    o.sp (S.rev R) = U.rev (o.sp R) := by
  refine o.sp_pre_of_split _ (bip.lift bip.snd bip.fst) ?_ _
  simp [bip.seq_lift]

theorem deficit_rev (R : S.pred (bip X Y)) :
    o.deficit (S.rev R) = gap ⊤ (U.ran (o.sp R)) := by
  rw [deficit, o.sp_rev, U.dom_rev]

/-- An arrow which specializes well. -/
structure GoodFn (R : S.pred (bip X Y)) : Prop where
  fn : S.IsFn R
  sp_fn : U.IsFn (o.sp R)

theorem goodFn_graph (f : Mor X Y) : o.GoodFn (S.graph f) :=
  ⟨S.isFn_graph _, by rw [o.sp_graph]; exact U.isFn_graph _⟩

namespace GoodFn

variable {o} {R : S.pred (bip X Y)} (h : o.GoodFn R)
include h

theorem deficit_zero : o.deficit R = 0 := by
  rw [deficit, h.sp_fn.1, gap_self]

theorem sp_fat (p) :
    o.sp (S.fat R p) = U.fat (o.sp R) (o.sp p) := by
  symm
  apply eq_of_le_of_rk_ge
  · exact (sup_le_sup le_rfl (o.le_sp_map ..)).trans (o.le_sp_sup ..)
  · rw [o.rk_sp, h.fn.rk_fat, h.sp_fn.rk_fat, o.rk_top, o.rk_sp, mul_add]

theorem sp_feed (A : S.pred (bip V W)) (f : Mor (bip V W) X) :
    o.sp (S.feed A f R) = U.feed (o.sp A) f (o.sp R) := by
  apply eq_of_le_of_rk_ge (o.sp_feed_le ..)
  simp [S.rk_feed, U.rk_feed, h.sp_fn.1, h.sp_fn.2, h.fn.1, h.fn.2, o.rk_sp, gap]

theorem sp_seq {T : S.pred (bip Y Z)} (k : o.GoodFn T) :
    o.sp (S.seq R T) = U.seq (o.sp R) (o.sp T) := by
  symm
  apply eq_of_le_of_rk_ge
  · simpa only [k.sp_feed] using! o.le_sp_map
      (bip.lift (bip.fst ≫ₐ bip.fst) bip.snd) (S.feed R bip.snd T)
  · rw [o.rk_sp, (h.fn.seq k.fn).rk_rel, (h.sp_fn.seq k.sp_fn).rk_rel, o.rk_top]

theorem seq {T : S.pred (bip Y Z)} (k : o.GoodFn T) :
    o.GoodFn (S.seq R T) :=
  ⟨h.fn.seq k.fn, by rw [h.sp_seq k]; exact h.sp_fn.seq k.sp_fn⟩

theorem sp_plus {T} (k : o.GoodFn T) :
    o.sp (S.plus R T) = U.plus (o.sp R) (o.sp T) := by
  symm
  apply eq_of_le_of_rk_ge
  · unfold RawPP.plus
    dsimp only
    rw [← k.sp_feed]
    exact o.le_sp_map ..
  · rw [o.rk_sp, (h.fn.plus k.fn).rk_rel, (h.sp_fn.plus k.sp_fn).rk_rel, o.rk_top]

theorem plus {T} (k : o.GoodFn T) :
    o.GoodFn (S.plus R T) :=
  ⟨h.fn.plus k.fn, by rw [h.sp_plus k]; exact h.sp_fn.plus k.sp_fn⟩

omit h in
private theorem rk_restrict (hf : S.IsFn R) (p) :
    rk (R ⊓ S.pre bip.fst p) = rk p := by
  have e : gap (S.dom R) p = gap R (S.pre bip.fst p) := S.gap_map_eq ..
  rwa [hf.1, gap, top_inf_eq, gap, hf.rk_rel, sub_right_inj, eq_comm] at e

theorem sp_restrict (p) :
    o.sp (R ⊓ S.pre bip.fst p) = o.sp R ⊓ U.pre bip.fst (o.sp p) := by
  apply eq_of_le_of_rk_ge
  · exact (o.sp_inf_le ..).trans (inf_le_inf le_rfl (o.sp_pre_le ..))
  · rw [rk_restrict h.sp_fn, o.rk_sp, o.rk_sp, rk_restrict h.fn]

theorem image_sp_le (p) :
    U.image (o.sp R) (o.sp p) ≤ o.sp (S.image R p) := by
  unfold RawPP.image
  rw [← h.sp_restrict]
  exact o.le_sp_map ..

theorem inc {p q} (hle : S.image R p ≤ q) :
    U.image (o.sp R) (o.sp p) ≤ o.sp q :=
  (h.image_sp_le p).trans (o.mono hle)

end GoodFn

end OAI.NumberTheory.Langlands.Obs
