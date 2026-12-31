module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sound
public import OAI.NumberTheory.Langlands.LatticeModifications.Tight
public import OAI.NumberTheory.Langlands.PressureBook

/-!
# Physical model of the array surface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

lemma Snapshot.completeThrough {C : Ac} [Abel C] [EMeasured C] [ELengthComplete C]
    {X : C} (a : Shutter X) : CompleteThrough (Snapshot a) := by
  intro t
  have h : LipschitzWith 1 (lower t : Snapshot a → _) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one, one_mul]
    exact add_le_add (gap_lower_le ..) (gap_lower_le ..)
  exact (isClosed_eq h.continuous continuous_const).isComplete

namespace SaleBook

open Filter
open scoped ENNReal Ac Topology

universe u v
variable {I : Type u} {U : UFrame I} (S : Sound U)
  {C : I → Ac.{v}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  [Serre.Available.{max u v}]
  [∀ i, Tau (C i)]
  {X Y : ∀ i, C i}
  {sites : I → Type*}
variable {S} (B : SaleBook S X sites)
  {p q : (Σ i, sites i) → ℝ} {a : S.Pic X} {y : ∀ i, Sb (X i)}

lemma _root_.OAI.NumberTheory.Langlands.LatticeModifications.Sound.Shows.capture (h : S.Shows y a) : S.capture y = a := by
  unfold Sound.capture
  rw [dite_eq_left (h.val.symm ▸ a.lt)]
  exact Snapshot.val_injective h.val

private lemma capture_basket (hp : OrderSheet.CanFile U B.Writes p) :
    S.Shows (B.basket p) (S.capture (B.basket p)) := by
  obtain ⟨H, hH⟩ := hp.above
  exact S.shows_capture _ (basket_bound hp.pos (UFrame.eventually_sites.mp hH))

def book : OrderSheet U sites (S.Pic X) where
  writes := B.Writes
  take p := S.capture (B.basket p)
  writes_empty := B.writes_empty
  writes_union := Writes.union
  writes_sub h e := h.subset_ae (UFrame.eventually_sites.mp e)
  take_zero := by
    refine (S.shows_bot.congr (.of_forall fun i => ?_)).capture
    rw [B.basket_eq _ ∅ (fun _ h => (lt_irrefl _ h).elim), Finset.sup_empty]
    rfl
  take_mono' {p q} hp hq e := by
    refine (B.capture_basket hp).mono (B.capture_basket hq) ?_
    obtain ⟨H, hH⟩ := hq.above
    filter_upwards [B.basket_le_iff p hp.pos, B.basket_le_iff q hq.pos, B.item_mono H,
      UFrame.eventually_sites.mp hH, UFrame.eventually_sites.mp e] with i fp fq hm hH e
    apply (fp _).mpr
    intro x
    rcases le_max_iff.mp (e x) with h | h
    · exact (hm x _ _ h (hH x)).trans ((fq _).mp le_rfl x)
    · exact (B.item_free _ _ h).le.trans bot_le
  take_max' {p q} hp hq := by
    refine (((B.capture_basket hp).sup (B.capture_basket hq)).congr ?_).capture
    obtain ⟨H, hH⟩ := hp.above
    obtain ⟨K, hK⟩ := hq.above
    have h : B.Writes {x | 0 < max (p x) (q x)} := by
      simpa only [lt_max_iff, Set.ofPred_or] using hp.pos.union hq.pos
    filter_upwards [B.basket_le_iff p hp.pos, B.basket_le_iff q hq.pos,
      B.basket_le_iff (fun x => max (p x) (q x)) h, B.item_mono H, B.item_mono K,
      UFrame.eventually_sites.mp hH, UFrame.eventually_sites.mp hK]
      with i fp fq f mp mq bp bq
    apply eq_of_forall_ge_iff
    intro y
    rw [Pi.sup_apply, sup_le_iff, fp, fq, f, ← forall_and]
    refine forall_congr' fun x => ?_
    rcases le_total (p ⟨i, x⟩) (q ⟨i, x⟩) with e | e
    · rw [max_eq_right e, and_iff_right_iff_imp]
      exact le_trans (mq x _ _ e (bq x))
    · rw [max_eq_left e]
      exact ⟨And.left, fun hy => ⟨hy, (mp x _ _ e (bp x)).trans hy⟩⟩
  take_sub' {p d} hp hd := by
    refine (((B.capture_basket hp).lower d).congr ?_).capture
    obtain ⟨H, hH⟩ := hp.above
    have h : B.Writes {x | 0 < p x - d} :=
      hp.pos.subset_ae (.of_forall fun _ _ e => hd.trans_lt (sub_pos.mp e))
    filter_upwards [B.basket_le_iff p hp.pos, B.basket_le_iff (fun x => p x - d) h,
      B.item_lower H, UFrame.eventually_sites.mp hH] with i fp f low b
    apply eq_of_forall_ge_iff
    intro y
    rw [Mor.push_le_iff, fp, f]
    exact forall_congr' fun x => by rw [← Mor.push_le_iff, low x _ _ (b x) hd]

lemma shows_take (hp : B.book.Files p) :
    S.Shows (B.basket p) (B.book.take p) := B.capture_basket hp

variable {B}

/-- To honor page `p` means to cover all affordable portions. -/
def Honors (B : SaleBook S X sites) (a : S.Pic X) (p : (Σ i, sites i) → ℝ) : Prop :=
  ∀ q ≤ p, B.book.Files q → B.book.take q ≤ a

namespace Tight

lemma take_le (h : B.Tight p y) (e : S.Shows y a) (hp : B.book.Files p) :
    B.book.take p ≤ a :=
  ((B.shows_take hp).le_iff e).mpr ((S.sub_le_iff ..).mpr fun _ => h.gap_basket hp.pos)

lemma honors (h : B.Tight p y) (e : S.Shows y a)
    {H : ℝ} (hb : ∀ᶠ x in U.sites sites, p x ≤ H) : B.Honors a p :=
  fun _ le hq => (h.down (.of_forall fun _ _ => le _) (UFrame.eventually_sites.mp hb)).take_le e hq

end Tight

lemma Honors.tighten [U.CI] (h : B.Honors a p) (e : S.Shows y a)
    {H : ℝ} (hb : ∀ᶠ x in U.sites sites, p x ≤ H) :
    ∃ q ≤ p, B.book.Files q ∧ S.Shows (y ⊔ B.basket q) a ∧ B.Tight p (y ⊔ B.basket q) := by
  have files q (le : q ≤ p) (w : B.Writes {x | 0 < q x}) : B.book.Files q :=
    ⟨⟨H, hb.mono fun x hx => (le x).trans hx⟩, w⟩
  obtain ⟨q, le, w, t⟩ := B.tighten p y (by
    intro q le w ε hε
    have f := files q le w
    have hs := ((B.shows_take f).le_iff e).mp (h q le f)
    exact (((S.sub_le_tendsto ..).mp hs).eventually (gt_mem_nhds hε)).mono
      fun i => (div_lt_iff₀ (S.scale_pos i)).mp)
  have f := files q le w
  exact ⟨q, le, f, sup_eq_left.mpr (h q le f) ▸ e.sup (B.shows_take f), t⟩

lemma Honors.tight [U.CI] (h : B.Honors a p)
    {H : ℝ} (hb : ∀ᶠ x in U.sites sites, p x ≤ H) :
    ∃ y, S.Shows y a ∧ B.Tight p y := by
  obtain ⟨_, e⟩ := S.exists_shows a
  obtain ⟨_, -, -, e, t⟩ := h.tighten e hb
  exact ⟨_, e, t⟩

lemma honors_of_covers {D : Set (U.Sky sites)} {g : U.Sky sites → ℝ}
    (e : B.book.surface.Covers a D g) (f : OrderSheet.Within D g p) :
    B.Honors a p :=
  fun _ le hq => OrderSheet.covers_take e hq
    (fun _ _ hc hx => f hc (U.sees_mono (fun y hy => le_trans hy (le y)) hx))

lemma covers_sees {s : Set (Σ i, sites i)} {c : ℝ} :
    B.book.surface.Covers a (U.sees s) (fun _ => c) ↔
      B.Honors a (s.indicator fun _ => c) := by
  refine ⟨fun e => honors_of_covers e (OrderSheet.within_tab fun _ hx => ⟨hx, le_rfl⟩), ?_⟩
  intro h
  rw [OrderSheet.covers_sees]
  rcases le_total c 0 with he | he
  · exact OrderSheet.clear_free he
  intro t w sub
  refine h _ (fun x => ?_) (B.book.files_tab w c)
  by_cases hx : x ∈ t
  · simp [hx, sub hx]
  by_cases g : x ∈ s <;> simp [hx, g, he]

lemma Tight.covers {s : Set (Σ i, sites i)} {c : ℝ}
    (h : B.Tight (s.indicator fun _ => c) y) (e : S.Shows y a) :
    B.book.surface.Covers a (U.sees s) (fun _ => c) :=
  covers_sees.mpr (h.honors e (H := max c 0)
    (.of_forall fun x => by by_cases hx : x ∈ s <;> simp [hx]))

end SaleBook

end OAI.NumberTheory.Langlands.LatticeModifications

