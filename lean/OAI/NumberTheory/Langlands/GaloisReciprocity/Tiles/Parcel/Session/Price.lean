module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Session.Runner
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.GhostOps

import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Chase

/-!
# Picking a row by pressure and an eta price
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
open scoped _root_.OAI.Analysis.Langlands

open Logic.Langlands.Pulse Real Stage

namespace Session

open Analysis.Langlands


variable [Scope] [Clock] [Scene] [Site] [Receiver] [Roster] [Packet] [CastMembers]
open Scene Site Receiver Roster Packet CastMembers

abbrev plan [Tick] := recipe A.start
abbrev Paint [Tick] := L.F.board.Flag A.All

/-- The center restricted to a low slot. -/
abbrev paint [Tick] (z : Paint) (i : Row) :=
  (L.atBand .low (lo i)).flag z

/-- Row extraction expense. -/
def price [Tick] (i : Row) := e * packet.loss (lo i) gain

lemma plan_ready : Recipe.Ready plan :=
  Journey.ready (x := fun b (_ : Unit) => A.start b) road
    (fun i _ => (fund_start (lo_ok i)).cheap world.works ((lo_ok i).bench _))

variable {z : ∀ [Tick], Paint}

lemma z_limited (h : Steam plan z) : Limited (gap z 0) :=
  steam_limited world.works plan_ready h (fun i => start_limited (lo_ok i.1))

lemma z_strength (h : Steam plan z) : ∃ a : ℝ, 0 < a ∧ uf.std a ≤ dot z z := by
  obtain ⟨a,b,s⟩ := stake
  refine ⟨_,div_pos (sq_pos_of_pos s.pos) (mul_pos (by norm_num) s.cash),
    Receiver.hold s A.readingPort (by pace [rt]) plan_ready h (.pure rfl) ?_ ?_ ?_⟩
  · change glim (log 1) ≼ₙ glim T
    pace [hT]
  · exact fun i => show glim (lo i).t ≼ₙ glim T from by pace [lo_t i,hT]
  · intro i
    apply chill.mono
    apply leO_of_abs_le
    pulse [awake,(lo_ok i.1).fits] with a g
    rw [abs_of_nonneg dist_nonneg]
    exact (a.wrapped g).trans (le_abs_self _)

lemma paint_limited (h : Steam plan z) (i : ∀ [Tick], Row) : Limited (gap (paint z i) 0) :=
  (z_limited h).mono <| leO_of_abs_le <| by
    rw [abs_of_nonneg (gap_nonneg ..)]
    exact (Cross.slot_le world.works ((lo_ok i).bench _) _).trans (le_abs_self _)

omit [CastMembers] in
lemma price_nonneg [Tick] (i : Row) : 0 ≤ price i :=
  mul_nonneg (by positivity) (packet.loss_nonneg ..)

open scoped BigOperators

lemma mean_price : Infinitesimal (ink (𝔼 i : plan.cell, price i.1)) := by
  have g : Often (0 ≤ 𝔼 i : plan.cell, price i.1) :=
    .pure (Finset.expect_nonneg fun i _ => price_nonneg _)
  have c : Often (e * (𝔼 i : plan.cell, price i.1) ≤ 1) := by
    pulse [Packet.cheap] with h
    change ↑e * (𝔼 i : Row × Unit, price i.1) ≤ 1
    rw [Fintype.expect_equiv (Equiv.prodUnique Row Unit) (fun i => price i.1) price (fun i => rfl)]
    simp only [price, ← Finset.mul_expect, ← mul_assoc, ← sq, ← Nat.cast_pow]
    exact h
  exact ink_tiny.mpr (by pace [rough,g,c])

/-- A race row, with appreciable pressure, and with negligible
loss in every letter on our final scale. -/
structure Race (z : ∀ [Tick], Paint) (r : ∀ [Tick], Row) : Prop where
  steam : Steam plan z
  start : ∃ a : ℝ, 0 < a ∧ uf.std a ≤ dot (A.start (lo r)) (paint z r)
  paid : Limited (glim (price r))

lemma racing (h : Steam plan z) : ∃ r : ∀ [Tick], Row, Race z r := by
  obtain ⟨a,pos,c⟩ := z_strength h
  obtain ⟨i,w⟩ := pick_cell h (fun i => price i.1)
  let r : ∀ [Tick], Row := i.1
  change dot z z + ink (price r) ≤
    dot (A.start (lo r)) (paint z r) + ink (𝔼 i : plan.cell, price i.1) at w
  have n : 0 ≤ ink (price r) := ink_nonneg (by pulse; exact price_nonneg _)
  have l := start_limited (lo_ok r)
  have m := paint_limited h r
  have b : Limited (dot (A.start (lo r)) (paint z r)) :=
    (l.mul m).mono (leO_of_abs_le ((dot_abs l.moderate m.moderate).trans (le_abs_self _)))
  refine ⟨r,h,⟨a/2,by positivity,?_⟩,ink_limited.mp ?_⟩
  · growth [w,n,c,pos,mean_price]
  · growth [w,n,c,b,mean_price]

lemma race (hp : Pressure) : ∃ (z : ∀ [Tick], Paint) (r : ∀ [Tick], Row), Race z r := by
  obtain ⟨bot,g⟩ := hp _ world.works
  exact ⟨_, racing (g.answers plan_ready)⟩

namespace Race

variable {r : ∀ [Tick], Row} (h : Race z r)
include h

lemma loss (i : ∀ [Tick], Segment) :
    Negligible (glim k) (ink (gain * P.loss (lo r) (packet.pick i))) := by
  have g : Often ((gain * P.loss (lo r) (packet.pick i))^2 ≤ packet.loss (lo r) gain) :=
    .pure (packet.loss_one ..)
  have b := h.paid
  unfold price at b
  exact ink_negl.mpr (by pace [g,b,rough,hk,kb])

/-- To win, it suffices to control pressure losses per letter. -/
lemma finish (drop : ∀ i : ∀ [Tick], Segment, Negligible (glim k)
    (max (dot (A.path (lo r) i.castSucc) (paint z r) -
          dot (A.path (lo r) i.succ) (paint z r)) 0)) :
    False := by
  have t : Infinitesimal (dot (A.path (lo r) (Fin.last _)) (paint z r)) := by
    have l := final_tiny (lo_ok r)
    have m := paint_limited h.steam r
    growth [l,m,dot_abs l.limited.moderate m.moderate]
  have d : Negligible (glim k) (max
      (dot (A.path (lo r) 0) (paint z r) -
       dot (A.path (lo r) (Fin.last _)) (paint z r)) 0) :=
    Chase.total_drop kb.subpower.moderate short
      (fun i => pairing (A.path (lo r) i) (paint z r)) drop
  obtain ⟨a,b,c⟩ := h.start
  have c' : uf.std a ≤ dot (A.path (lo r) 0) (paint z r) := c
  growth [hk,b,c',d,t]

end Race

end Session

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
