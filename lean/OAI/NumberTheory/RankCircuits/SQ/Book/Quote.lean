/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Book.Drift
public import OAI.NumberTheory.RankCircuits.SQ.Transfer.Drop

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck}
variable [Soundness]

variable {s : Slot}

def bid (k : Setup z) (s : Slot) (X : (z.X s).Sub) (M : (k.screen s).Sub) :=
  (k.skin s).d X - toll k.corr.c (k.read s X) M

def share (k : Setup z) (s : Slot) (Z : k.space.Sub)
    (M N : (k.screen s).Sub) :=
  M ⊔ (k.scan s Z ⊓ N)

def rebate (k : Setup z) (s : Slot) (U : (z.V k.W.v).Sub) (X : (z.X s).Sub) :=
  Scale.sumOn k.roof.pays ((z.sec k.W.v).refund (k.skin s) (k.enter s) U X)

section
omit [Soundness]

variable (k)
@[legal] theorem legal_bid : Legal k.bid := by unfold bid; legal
@[legal] theorem legal_share : Legal k.share := by unfold share; legal
@[legal] theorem legal_rebate : Legal k.rebate := by unfold rebate; legal

theorem rebate_nonneg (s U X) : 0 ≤ k.rebate s U X := by
  unfold rebate; focus_sum
  exact (z.sec k.W.v).refund_nonneg (k.skin s) (k.enter s) U X

variable (hs : s.Good k.f)
include hs

theorem enter_bill : (z.sec k.W.v).Budget z.u (k.skin s) (k.enter s) 0 :=
  k.drop_budget (by trop) (by trop) k.exp_width z.u.mod_zero (by xtrop)

theorem enter_spec {p} (hp : z.Has p) :
    (z.sec k.W.v).Spec (k.skin s) p (k.enter s) (k.enterY s p) :=
  k.drop_spec (by trop) (by trop) k.exp_width _ hp

theorem carries_enter :
    Correction.Carries (z.sec k.W.v) (k.lensEye s k.W.v)
      (k.skin s) (k.eye s k.coat) (k.enter s) (fun _ => Hom.id _) where
  compat i := ⟨_, k.enter_spec hs (k.has i), by
    rw [Hom.id_comp]; exact (k.drop_eye_offset (by trop) k.exp_width i).symm⟩

theorem enter_safe {U} (u : z.r.Mod ((z.sec k.W.v).d U))
    {X} (p : z.r.Mod ((k.skin s).d X)) :
    z.r.Mod ((z.sec k.W.v).d ((k.enter s).stop U X)) ∧
    z.r.Mod ((k.skin s).d ((k.enter s).pass U X)) := by
  xrtrop only [(k.enter_bill hs).grade U X,u,p,
    z.sec_upper ((k.enter s).stop U X),(k.skin s).d_upper ((k.enter s).pass U X)]

omit hs in
theorem project_mono : Monotone (k.project s k.W.v) :=
  Correction.Port.read_mono _ _ _

end

variable {M N : (k.screen s).Sub} {Z : k.space.Sub}
    {X : (z.X s).Sub} {U : (z.V k.W.v).Sub}

section
omit [Soundness]

theorem project_source (sub : U ≤ k.source k.W.v Z) :
    k.project s k.W.v U ≤ k.scan s Z :=
  (k.project_eval s k.exp_width U).trans (k.scan_mono s (Hom.image_le.mpr sub))

theorem share_dim (le : M ≤ N) :
    (k.share s Z M N).dim = M.dim + (k.scan s Z).leak M - (k.scan s Z).leak N := by
  have t := (k.scan s Z).leak_inf N M
  rw [inf_eq_right.mpr le, (k.scan s Z ⊓ N).leak_eq M,sup_comm] at t
  unfold share; cash only [t]

theorem share_leak (sub : U ≤ k.source k.W.v Z) :
    (k.project s k.W.v U).leak (k.share s Z M N) ≤ (k.project s k.W.v U).leak N := by
  apply le_trans (Sub.leak_anti_right _ (show k.scan s Z ⊓ N ≤ _ from le_sup_right))
  rw [Sub.leak_inf, Sub.leak_eq_zero.mpr (project_source sub),
    inf_eq_left.mpr (project_source sub),zero_add]

theorem entry_gain (hs : s.Good k.f)
    (u : z.r.Mod ((z.sec k.W.v).d U)) (p : z.r.Mod ((k.skin s).d X))
    (sub : U ≤ k.source k.W.v Z) (le : M ≤ N) :
    let V := (k.enter s).stop U X
    let Y := (k.enter s).pass U X
    ((z.sec k.W.v).d U - (k.project s k.W.v U).leak N +
      k.corr.c * (k.scan s Z).leak N + k.bid s X M + k.rebate s U X).val
    ≤ₐ[k.T.v]
    ((z.sec k.W.v).d V - (k.project s k.W.v V).leak M +
      k.corr.c * (k.scan s Z).leak M + k.bid s Y (k.share s Z M N)).val := by
  have live : z.Live s := by trop
  have tax := (k.carries_enter hs).grade U X (k.share s Z M N) M
  have m : M ≤ k.share s Z M N := le_sup_left
  rw [Correction.Port.identity,Hom.id_stop,Hom.id_pass,inf_eq_right.mpr m,sup_eq_left.mpr m] at tax
  have bill := k.enter_bill hs
  have g := (z.sec k.W.v).grade_rebate (k.skin s) (k.enter s) U X u p (bill.afford (by trop))
  rw [← k.corr.credit_add] at g
  dsimp only
  unfold bid rebate toll
  rw [share_dim le,← k.read_slot live 0 k.ready_coat,← k.read_slot live 0 k.ready_coat]
  have l := share_leak (M := M) (N := N) sub
  unfold project at *
  xrtrop +zetaDelta (tier := 0) only [tax,g,bill.pole,l]

theorem Paid.safe (p : k.Paid s X) : z.r.Mod ((k.skin s).d X) := by
  have h : z.r.Mod ((k.body s 0).d X) := by xtrop only [p]
  exact (k.slot_mod_iff ..).mp h

theorem score_card (hs : s.Good k.f) (p : z.r.Mod ((k.skin s).d X)) :
    (k.body s 0).d X =ₐ[z.r.v] ((k.skin s).d X - k.cost s X).val :=
  k.slot_degree (by trop) k.ready_coat p

end

theorem cog_price (hs : s.Good k.f) (X) :
    (k.cog hs).price (k.read s X) = k.cost s X := by
  unfold Correction.Wheel.price cost
  exact congrArg _ (funext fun i => by rw [Correction.Wheel.orbit,k.cog_turn])

theorem bid_upper {hs : s.Good k.f}
    (p : z.r.Mod ((k.skin s).d X)) (m : (k.cog hs).Still k.T M) :
    k.bid s X M ≤ₐ[k.T.v] (k.body s 0).d X := by
  have t := m.price_le (k.read s X) (by trop)
  rw [cog_price] at t
  unfold bid; xrtrop only [t,score_card hs p]

structure Sound (hs : s.Good k.f) (X : (z.X s).Sub) (M : (k.screen s).Sub) : Prop where
  paid : k.Paid s X
  best : (k.cog hs).Best (k.read s X) M

theorem sound_bot (hs : s.Good k.f) : Sound hs ⊥ ⊥ := by
  refine ⟨k.paid_bot s, ?_⟩
  rw [k.read_bot (by trop)]
  exact ((k.cog hs).still_bot _).best

theorem sound_top (hs : s.Good k.f) : Sound hs ⊤ ⊤ := by
  refine ⟨k.paid_top hs, ?_⟩
  rw [k.read_top hs]
  exact ((k.cog hs).still_top _).best

theorem Sound.quiet {hs : s.Good k.f} (h : Sound hs X M) :
    (k.cog hs).Still k.J M :=
  h.best.still.mono (by trop)

theorem Sound.bid {hs : s.Good k.f} (h : Sound hs X M) :
    k.bid s X M =ₐ[k.T.v] (k.body s 0).d X := by
  have e := h.best.price_eq
  rw [cog_price] at e
  unfold Setup.bid; xrtrop only [e,score_card hs h.paid.safe]

theorem scan_still (hs : s.Good k.f) (h : k.Fixed Z) :
    (k.cog hs).Still k.T (k.scan s Z) := by
  intro i
  rw [Correction.Wheel.orbit,k.cog_turn]
  exact ((k.car hs).scan_spin h i).tiny

theorem share_still {hs : s.Good k.f} (h : k.Fixed Z)
    (m : (k.cog hs).Still k.J M) (n : (k.cog hs).Still k.J N) :
    (k.cog hs).Still k.T (k.share s Z M N) :=
  (m.mono (by trop)).sup ((scan_still hs h).inf (n.mono (by trop)))

end OAI.NumberTheory.RankCircuits.SQ.Setup
