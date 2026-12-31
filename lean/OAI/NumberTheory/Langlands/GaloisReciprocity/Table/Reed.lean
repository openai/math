module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Link.Tap
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Event
public import OAI.NumberTheory.Langlands.RankPP.Emb.RankEmbHom
import Mathlib.Tactic.Linarith

/-!
# Changing a sequence of splittings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

variable {C : Ac.{0}} {S T : RankPP C} {X : C}

/-- Shared highs, two choices of low complements. -/
@[ext] structure Reed (S : RankPP C) (X : C) where
  hi : ℕ → S.pred X
  src : ℕ → S.pred X
  dst : ℕ → S.pred X
  left (i) : IsCompl (src i) (hi i)
  right (i) : IsCompl (dst i) (hi i)
  step (i) : hi (i+1) ≤ hi i

namespace Reed

open Link
variable (r : Reed S X)

def near (i : ℕ) : Event (S.pred X) := ⟨_,_,r.left i⟩
def far (i : ℕ) : Event (S.pred X) := ⟨_,_,r.right i⟩

def bin (i) := r.hi i ⊓ r.src (i+1)

def aim (i) := r.hi i ⊓ r.dst (i+1)

lemma refill (i) : r.bin i ⊔ r.hi (i+1) = r.hi i := by
  rw [bin,inf_sup_assoc_of_le _ (r.step i),(r.left _).sup_eq_top,inf_top_eq]

lemma reaim (i) : r.aim i ⊔ r.hi (i+1) = r.hi i := by
  rw [aim,inf_sup_assoc_of_le _ (r.step i),(r.right _).sup_eq_top,inf_top_eq]

def thread (i) := tap (r.bin i) (r.dst (i+1)) (r.hi (i+1))

def spool : ℕ → Double S X
  | 0 => tap (r.src 0) (r.dst 0) (r.hi 0)
  | i+1 => spool i ⊔ r.thread i

def graph (n) := r.spool n ⊔ tap (r.hi n) ⊤ ⊥

lemma spool_mono : Monotone r.spool :=
  monotone_nat_of_le_succ fun i => by rw [spool]; exact le_sup_left

lemma thread_graph {i n} (h : i < n) : r.thread i ≤ r.graph n :=
  le_sup_of_le_left (((show r.thread i ≤ r.spool (i+1) by rw [spool]; exact le_sup_right).trans
    (r.spool_mono h)))

lemma low_graph (n) : tap (r.src 0) (r.dst 0) (r.hi 0) ≤ r.graph n := by
  simpa [spool] using (r.spool_mono (Nat.zero_le n)).trans
    (show r.spool n ≤ r.graph n from le_sup_left)

private lemma subadd (a b : Double S X) : rk (a ⊔ b) ≤ rk a + rk b := by
  rw [← rk_sup_add_rk_inf]; exact le_add_of_nonneg_right (S.rk_nonneg _)

lemma spool_rank (n) : rk (r.spool n) + rk (r.hi n) ≤ rk (⊤ : S.pred X) := by
  induction n with
  | zero =>
    rw [spool,tap_rank (r.right _), ← rk_sup_add_rk_inf, (r.left _).sup_eq_top,
      (r.left _).inf_eq_bot,S.rk_bot, add_zero]
  | succ n ih =>
    rw [spool]
    refine (add_le_add_left (subadd ..) _).trans ?_
    have d : Disjoint (r.bin n) (r.hi (n+1)) := (r.left _).disjoint.mono_left inf_le_right
    rwa [thread,tap_rank (r.right _),add_assoc,← rk_sup_add_rk_inf (r.bin n), r.refill,
      d.eq_bot,S.rk_bot,add_zero]

lemma cable (n) : Cable (r.graph n) where
  rank := (subadd ..).trans (by rw [tap_rank isCompl_top_bot]; exact r.spool_rank n)
  fst := by
    set y := S.map bip.fst (r.graph n)
    have l := mono_map bip.fst (r.low_graph n)
    rw [tap_fst, (r.right _).sup_eq_top, inf_top_eq] at l
    have h (i) (hi : i ≤ n) : r.hi i ≤ y := by
      induction hi using Nat.decreasingInduction with
      | self =>
        have := mono_map bip.fst
          (show tap (r.hi n) ⊤ ⊥ ≤ r.graph n from le_sup_right)
        rwa [tap_fst,sup_bot_eq,inf_top_eq] at this
      | of_succ i hi ih =>
        have := mono_map bip.fst (r.thread_graph hi)
        rw [thread,tap_fst,(r.right _).sup_eq_top,inf_top_eq] at this
        rw [← r.refill]; exact sup_le this ih
    exact top_unique ((r.left 0).sup_eq_top.ge.trans (sup_le l (h 0 (Nat.zero_le _))))
  snd := by
    set y := S.map bip.snd (r.graph n)
    have l := mono_map bip.snd (r.low_graph n)
    rw [tap_snd,(r.left _).sup_eq_top,top_inf_eq] at l
    have h (i) (hi : i ≤ n) : r.hi i ≤ y := by
      induction hi using Nat.decreasingInduction with
      | self =>
        have := mono_map bip.snd
          (show tap (r.hi n) ⊤ ⊥ ≤ r.graph n from le_sup_right)
        rwa [tap_snd,sup_bot_eq,inf_top_eq] at this
      | of_succ i hi ih =>
        have := mono_map bip.snd (r.thread_graph hi)
        rw [thread,tap_snd,r.refill] at this
        rw [← r.reaim]; exact sup_le this ih
    exact top_unique ((r.right 0).sup_eq_top.ge.trans (sup_le l (h 0 (Nat.zero_le _))))

def play (n : ℕ) : Turn (S.pred X) := (r.cable n).turn

lemma play_bin {i n} (h : i < n) {x} (hx : x ≤ r.bin i) :
    r.play n x = (r.far (i+1)).proj x :=
  (r.cable n).tap_turn (r.right _) (r.thread_graph h) hx

lemma play_low (n) {x} (hx : x ≤ r.src 0) :
    r.play n x = (r.far 0).proj x :=
  (r.cable n).tap_turn (r.right _) (r.low_graph _) hx

lemma play_high {n x} (hx : x ≤ r.hi n) :
    r.play n x = x := by
  rw [play, (r.cable n).tap_turn isCompl_top_bot le_sup_right hx, sup_bot_eq, inf_top_eq]

lemma test {x} (hs : ∀ i, (r.near i).Splits x)
    {n} (y : S.pred X)
    (mid : ∀ i < n, x ⊓ r.bin i ≤ y)
    (low : x ⊓ r.src 0 ≤ y)
    (high : x ⊓ r.hi n ≤ y) : x ≤ y := by
  have h i (hi : i ≤ n) : x ⊓ r.hi i ≤ y := by
    induction hi using Nat.decreasingInduction with
    | self => exact high
    | of_succ i hi ih =>
      have e : (r.near (i+1)).Splits (r.hi i) := by
        rw [← r.refill]
        exact (Event.splits_yes inf_le_right).sup (Event.splits_no le_rfl)
      rw [← (hs _).inf e, inf_assoc]
      exact sup_le (mid i hi) ((inf_le_inf inf_le_left le_rfl).trans ih)
  rw [← hs 0]
  exact sup_le low (h 0 (Nat.zero_le _))

lemma fixed {x} (hn : ∀ i, (r.near i).Splits x) (hf : ∀ i, (r.far i).Splits x) (n) :
    r.play n x = x := by
  refine eq_of_le_of_rk_ge ?_ (r.play n |>.rank x).ge
  rw [← (r.play n).le_symm]
  apply r.test hn (n:=n)
  · intro i hi
    rw [(r.play n).le_symm,r.play_bin hi inf_le_right]
    exact ((r.far _).proj_mono inf_le_left).trans (hf _).proj_le
  · rw [(r.play n).le_symm,r.play_low n inf_le_right]
    exact ((r.far _).proj_mono inf_le_left).trans (hf _).proj_le
  · rw [(r.play n).le_symm,r.play_high inf_le_right]
    exact inf_le_left

lemma play_map (f : S.Emb T) {q : Reed T X}
    (hi : ∀ i, q.hi i = f (r.hi i)) (src : ∀ i, q.src i = f (r.src i))
    (dst : ∀ i, q.dst i = f (r.dst i)) (n x) :
    q.play n (f x) = f (r.play n x) := by
  have e i : f (r.spool i) = q.spool i := by
    induction i with
    | zero => rw [spool, tap_map, spool, hi, src, dst]
    | succ i ih =>
      rw [spool,f.app_sup,ih,thread,tap_map]
      simp only [spool,thread,bin,hi,src,dst,f.app_inf]
  apply Cable.turn_map
  rw [graph,f.app_sup,e,tap_map,graph,hi,f.app_top,f.app_bot]

end Reed

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
