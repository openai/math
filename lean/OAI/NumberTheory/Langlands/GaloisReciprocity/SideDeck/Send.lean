module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck.Coil
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Edge
import OAI.NumberTheory.Langlands.Score.PairLayer
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.Profile.Mass
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Send inequality

Apply premium payment to the drive versus test at jointly
broad width, covering all the lens hits exactly. Then use the
pure reaction send inequality. Take the width down to the edge.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck

open ArithmeticIntersections Arith Seat Filter _root_.MeasureTheory

variable {R : Arith} {K : Sky} {k : Seat R K}
  {S : Static} {b : MountOp S R} {F : Surface K S}
  {D : LowDeck k b F} {A : Alphabet} {T : Frame (b.r.tile A).gen}
  {L X Y : Shape K} {P : k.Peeler}
  {x : (F.slot L).Cut A} {B : k.Ink T.bundle} {r : (F.slot X).Flag A} {w : ℝ}

open scoped Topology

private theorem layer {M : ℝ} (hM : 0 ≤ M) (hr : r.InRange 0 M)
    (u : (F.slot X).Cut A) :
    (∫ t in (0:ℝ)..M, rk (r.ge t ⊓ u)) = r.pair (.ind u) := by
  refine Eq.trans ?_ (Score.pair_ind_by_layer r.l2.l1 u).2.symm
  rw [intervalIntegral.integral_of_le hM, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp only
  by_cases h : t ≤ 0
  · rw [Set.indicator_of_notMem (fun ht => (not_lt_of_ge h) ht.1),
      hr.ge_eq_top h, inf_top_eq, ite_eq_left h, sub_self]
  rw [ite_eq_right h, sub_zero, inf_comm]
  rcases le_or_gt t M with g|g
  · exact Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨not_le.mp h, g⟩) _
  · rw [Set.indicator_of_notMem (fun ht => (not_le_of_gt g) ht.2),
      hr.ge_eq_bot g, bot_inf_eq, rk_bot]

namespace Session

variable (a : D.Session T P x B)
include a

private theorem rank_integral (hr : D.Replies T L B X r)
    (hw : X.thick.mass < w) (low : X.side = .low) (u : (F.slot X).Cut A) :
    (∫ t in (0:ℝ)..L.thick.moment, rk (k.react T.bundle B X.thick t w ⊓ D.read u w)) =
      X.mass * r.pair (.ind u) := by
  rw [← layer (Side.high.mass_nonneg _) hr.range, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [← a.lift hr t hw, ← a.deck.read_inf_apply, a.deck.rk_read hw,
    ← Surface.len, a.slot.len_eq, low]

variable {ι : Type} [Fintype ι] {d : ι → Shot}

private theorem shared [NeutralTensor R] (hr : D.Replies T L B X r)
    (low : X.side = .low) (h : Shot.Star d L (fun _ => X)) (u : (F.slot X).Cut A)
    (hw : L.thick.mass + X.thick.mass < w) :
    ↑(∑ i, F.hit (d i) x u : ℝ) ≤
      k.ht T.bundle w (D.read u w) + D.wood T x + ↑(X.mass * r.pair (.ind u) : ℝ) := by
  have l : L.thick.mass < w := (le_add_of_nonneg_right X.thick.mass_nonneg).trans_lt hw
  have m : X.thick.mass < w := (le_add_of_nonneg_left L.thick.mass_nonneg).trans_lt hw
  have w0 := L.thick.mass_nonneg.trans l.le
  have sub := (a.read u).le_slot m
  have disj : B w ⊓ D.read u w = ⊥ := by
    refine le_bot_iff.mp ((inf_le_inf (a.drive.read.le_slot l) sub).trans ?_)
    rw [← a.laws.slot_inf _ ((Profile.mass_sup_le_add ..).trans hw.le), ← a.laws.slot_bot _ w0]
    refine a.laws.slot_mono _ w0 ?_
    filter_upwards [hr.payload.off] with z hz
    exact hz.elim (fun e => inf_le_left.trans_eq e) (fun e => inf_le_right.trans_eq e)
  have hit (i) : ∀ᶠ t in atTop,
      F.hit (d i) x u ≤ k.premium (C := b.r.tile A) (d i).p t (B w) (D.read u w) := by
    by_cases g : (d i).Aims L X
    · refine (g.eventually_setting (k := k) (s := .low) hw).mono fun t set => ?_
      rw [a.exp.honest set, sp, a.active l, premium, disj, (a.station (h.on i)).sp_bot,
        rk_ap_bot, sub_zero]
      exact le_rfl
    · rw [Surface.hit, a.laws.unlit (h.on i) g, zero_mul]
      exact .of_forall fun _ => (a.station (h.on i)).premium_nonneg ..

  rw [add_assoc, add_comm]
  by_cases paid : k.ht T.bundle w (D.read u w) = ⊤
  · rw [paid, EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.mpr
        ⟨ne_of_gt (EReal.bot_lt_zero.trans_le a.wood_nonneg), EReal.coe_ne_bot _⟩)]
    exact le_top
  have send := (a.reaction hr).send hw _ sub paid
  rw [a.rank_integral hr m low] at send
  refine le_trans ?_ (add_le_add (send.trans (add_le_add a.wood_bound le_rfl)) le_rfl)
  rw [sub_eq_add_neg, add_right_comm, ← sub_eq_add_neg]
  rw [EReal.le_sub_iff_add_le (.inl (ht_ne_floor _))
    (.inr (EReal.add_ne_top (a.paid l) paid)), add_comm]
  obtain ⟨t, ht⟩ := (eventually_all.mpr hit).exists
  exact le_trans (add_le_add (le_add_of_nonneg_right
    (a.laws.ht_nonneg a.neutral w0 _)) le_rfl) (a.pays h t _ _ _ ht)

omit a in
private theorem front {x p q z : EReal} {m t : ℝ}
    (h : ∀ s, t < s → x ≤ p + ↑(s * m : ℝ) + q + z) :
    x ≤ p + ↑(t * m : ℝ) + q + z := by
  simp only [add_right_comm p _ q, add_right_comm (p+q) _ z] at h ⊢
  let y := p + q + z
  let f (s) : EReal × EReal := (y, ↑(s * m : ℝ))
  have c : Continuous f := continuous_const.prodMk <|
    continuous_coe_real_ereal.comp (continuous_id.mul continuous_const)
  have g := EReal.continuousAt_add (p := f t) (.inr (EReal.coe_ne_bot _))
    (.inr (EReal.coe_ne_top _))
  exact ge_of_tendsto (g.tendsto.comp ((c.tendsto t).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi t)))) (eventually_mem_nhdsWithin.mono h)

theorem send [NeutralTensor R] (hr : D.Replies T L B X r)
    (low : X.side = .low) (h : Shot.Star d L (fun _ => X)) (u : (F.slot X).Cut A) :
    ↑(∑ i, F.hit (d i) x u : ℝ) ≤
      D.edgeBill T u + ↑(L.thick.mass * (F.occ u).moment : ℝ) +
        D.wood T x + ↑(X.mass * r.pair (.ind u) : ℝ) := by
  refine front fun s hs => ?_
  have le := a.shared hr low h u (add_lt_add_of_lt_of_le hs le_rfl)
  rwa [a.price hr.payload.regular (lt_add_of_pos_left _
    (L.thick.mass_nonneg.trans_lt hs)) u, add_sub_cancel_right] at le

end Session
end OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck
