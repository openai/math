module

public import OAI.NumberTheory.ShaFiniteness.Ops.Turn

/-!
# A second charge after grading

Charge a simple (rounded chamber) experiment on the survivors, bin
by bin after the first charge and grading. We compare from below
against the result of charging on the original object:

* `second_lower` keeps the second bid and adds the first pairing.
* If both are at the same prime, `second_joint` has the joint bid.

In both estimates one also subtracts pairing against the paving
upper flag, to account for grading.

Key step: charging the bin through move cuts clamped to the bin
interval can only help, by saturation at bin boundaries. This
saturation is proved by also charging the opposite flags.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR

lemma undo_cadd {X : Type*} [Flags X] {x y z : X} (h : cadd y z = 0)
    (k : pair x y + pair x z = 0) :
    cadd (cadd x y) z = x := by
  have n := dist_cadd_le (cadd x y) z y z
  rw [h, dist_cadd_right, dist_self, add_zero, dist_origin] at n
  have g := pair_cadd (cadd x y) z x
  rw [pair_cadd_left, pair_comm z x] at g
  apply dist_le_zero.mp
  apply le_of_sq_le_sq _ le_rfl
  rw [dist_sq_eq]
  linarith [pow_le_pow_left₀ (size_nonneg _) n 2]

namespace Model
variable {D : Script} [TapeTheory] [FlagTheory.{1}]
    (S : Model D) (e : ℕ ↪ ℕ) (p : Nat.Primes)

/-- A fresh simple charge admitting an opposite on the survivors. -/
structure Fresh where
  Q : VPlace D.K p → S.State
  opp : VPlace D.K p → S.State
  g : Levels
  supports : ∀ v, g.Supports (Q v)
  level : ∀ v t, S.meter.Level (Set.range e) (cut (Q v) t)
  opp_level : ∀ v, SimpleOn {u | S.meter.Level (Set.range e) u} (opp v)
  cancel : ∀ v, cadd (Q v) (opp v) = 0

lemma exists_fresh (c : VPlace D.K p → Chamber) (g : Levels) :
    ∃ F : S.Fresh e p,
      F.Q = (fun v => g.round (S.meter.eval ((c v).rename e))) := by
  have h (v) := S.meter.ch_eval ((c v).rename_range e)
  choose opp hop cancel using fun v => (h v).opp_round g
  exact ⟨⟨_,opp,g,fun _ => g.supports_round _,
    fun v => ((h v).level_round g).mem, hop, cancel⟩,rfl⟩

variable {S e p}

namespace Fresh
variable (F : S.Fresh e p)

abbrev hist := S.charges F.g F.Q

lemma simple (v) : Simple (F.Q v) := (F.supports v).simple

lemma cheap (v) : SimpleOn S.cheapLattice (F.Q v) :=
  ⟨F.simple _, fun t => S.cheap_level (F.level v t)⟩

lemma opp_cheap (v) : SimpleOn S.cheapLattice (F.opp v) :=
  (F.opp_level v).mono fun _ hu => S.cheap_level hu

lemma len_opp (v) : len (F.Q v) + len (F.opp v) = 0 := by
  rw [← len_cadd, F.cancel, len_zero]

lemma pay_opp {a} (ha : S.Silent e a) : -S.pay F.opp (indic a) = S.pay F.Q (indic a) := by
  unfold FS.pay
  symm; rw [eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [S.pair_silent_ind e ha (F.level v), S.pair_silent_ind e ha (F.opp_level v).mem,
    ← mul_add, ← add_mul, F.len_opp, zero_mul, mul_zero]

lemma undo {x} (hx : ∀ t, S.Silent e (cut x t)) (v) :
    cadd (cadd x (F.Q v)) (F.opp v) = x := by
  apply undo_cadd (F.cancel v)
  rw [S.pair_silent e hx (F.level v), S.pair_silent e hx (F.opp_level v).mem,
    ← mul_add, F.len_opp, mul_zero]

end Fresh

namespace Turn

variable {q : Nat.Primes} (T : S.Turn e p q) (F : S.Fresh e p)

lemma saturated {a} (ha : S.Silent e a) :
    S.gain F.Q T.hist a ≤ S.pay F.Q (indic a) := by
  rw [← F.pay_opp ha]
  by_cases h : p = q
  · subst q
    exact S.gain_le_rev T.supports (T.cheap rfl) F.cheap F.opp_cheap
      (fun v => F.undo (T.silent v).mem v) a
  · rw [S.gain_far h]
    exact S.gain_nil_le_rev F.cheap F.opp_cheap F.cancel a

/-- Moves for the fresh charge on the associated graded. -/
def after (i : T.P.Index) : S.tape.Hist :=
  (F.g.moves F.Q).instCut (fun W => (T.gr i W).val)

lemma persistent (W : S.states) :
    S.bid F.Q W + S.pay T.Q (indic W) ≤
      S.bid T.Q W + S.gain F.Q T.hist W := by
  by_cases h : p = q
  · subst q
    rw [← S.bid_cadd T.supports (T.cheap rfl) F.cheap,
      funext (fun v => cadd_comm (T.Q v) (F.Q v))]
    exact S.le_bid_cadd F.cheap (T.cheap rfl) W
  · rw [S.gain_far h, FS.bid, FS.bid, add_right_comm]
    exact add_le_add (add_le_add le_rfl (S.le_gain T.simple [] W)) le_rfl

variable [PriceTheory]

lemma score_after_ge (i W) :
    T.score i F.hist (T.gr i W) ≤ T.score i (T.after F i) (T.gr i W) :=
  add_le_add (S.rel_clamp F.supports (T.saturated F (T.silent_hi i))
    (T.P.lo_le_gr i W) (T.P.gr_le_hi i W)) le_rfl

variable {W : S.states}

lemma second_base (hW : S.Nice W) :
    S.bid T.Q W + S.gain F.Q T.hist W - pair T.P.upper (indic W) - F.g.hi * len W ≤
      ∑ i, T.score i (T.after F i) (T.gr i W) := by
  refine le_trans ?_ ((T.le_sum_score F.hist hW).trans
    (Finset.sum_le_sum fun i _ => T.score_after_ge F i W))
  rw [S.bid_eq T.supports (S.adm W), add_right_comm, S.gain_eq F.supports _ (S.adm W)]
  rw [show len W = len W.val from rfl]
  exact le_of_eq (by unfold hist Fresh.hist; ring)

lemma second_lower (hW : S.Nice W) :
    S.bid F.Q W + S.pay T.Q (indic W) - pair T.P.upper (indic W) - F.g.hi * len W ≤
      ∑ i, T.score i (T.after F i) (T.gr i W) :=
  (sub_le_sub (sub_le_sub (T.persistent F W) le_rfl) le_rfl).trans (T.second_base F hW)

lemma second_joint (T : S.Turn e p p) (F : S.Fresh e p) (hW : S.Nice W) :
    S.bid (fun v => cadd (T.Q v) (F.Q v)) W - pair T.P.upper (indic W) - F.g.hi * len W ≤
      ∑ i, T.score i (T.after F i) (T.gr i W) := by
  rw [S.bid_cadd T.supports (T.cheap rfl) F.cheap]
  exact T.second_base F hW

end Turn
end Model
end OAI.NumberTheory.ShaFiniteness
