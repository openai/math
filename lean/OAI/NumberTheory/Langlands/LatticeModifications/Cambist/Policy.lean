module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cambist.Shelf
public import OAI.NumberTheory.Langlands.LatticeModifications.Cambist.Letter
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Head

/-!
# Palette policy through a rebate season
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cambist

open Set

open Wall AG FieldSetup MGL Filigree
open Supply PIT Cuisine Stereo Mandate Filter

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {P : Site l y}

abbrev bank (H : Head P) : Bank l :=
  ⟨H.rise,H.stamps,H.D,H.k,P.t.sched⟩

lemma wing_nonempty (P : Site l y) (b : Bool) : Nonempty (P.side b) := by
  cases b
  · exact ⟨P.i⟩
  · exact ⟨P.j⟩

/-- Data static across wage renewals in one season. -/
structure Policy (H : Head P) where
  L : Layout P
  j : ℚ
  τ : ℝ
  lounge : Lounge H.rise
  mark : Bool → S.FanMap
  stamp : Bool → lounge.Seal
  a : ℚ
  A : ℚ

variable {H : Head P}

namespace Policy

variable (q : Policy H)

abbrev commission (b : Bool) := letter (bank H) q.lounge (q.mark b) (q.stamp b)

/-- Invoice at yaw z, total joint width x. -/
abbrev invoice (b : Bool) :=
  xi H.rise q.lounge.weave (q.mark b) P.s.w q.j P.F P.t.colors

abbrev passage := cross P.s.w q.j q.mark

abbrev letAt := lease (strait P q.τ) q.a

structure Signed : Prop where
  shelf : Shelf q.L q.j q.τ
  pos : 0 < q.a
  wider : q.a < q.A
  relay : Relay (bank H)
  aligned (b) : q.lounge.Aligned (q.mark b) (q.stamp b)
  ready : ∃ r, q.lounge.weave.Ready r
  mist : (Filigree.stage H.rise).Mist q.lounge.W
  spectrum (b) : Spectrum H.rise q.lounge.weave.aperture P.t.sched (P.side b) q.A

namespace Signed

variable [HaveLocale] {q} (h : q.Signed)
include h

lemma backed (b : Bool) : (q.commission b).Backed (P.side b) q.A :=
  h.relay.backed h.ready.choose_spec (h.spectrum b)

/-- Carry over the full closure of a passage mask. -/
lemma carries {b : Bool} {z z' : ℚ} {Ω : Worth.Mask S}
    (hp : q.passage b z z' Ω) :
    ∃ θ : ℝ, 0 < θ ∧ q.j ≤ ((z : ℝ) - z') * θ ∧
      ∀ f ∈ closure (Ω : Set _),
        (q.commission (!b)).Carries (q.commission b) P.s.w (toward b f) θ := by
  obtain ⟨⟨θ,ht,ht',ht'',hm⟩,hs⟩ := hp
  exact ⟨θ,ht,hm,fun f hf =>
    h.relay.carries h.ready.choose_spec h.mist (h.aligned _) (h.aligned _)
      (fast_of_panel ht' ht.le ht'') (hs f hf)⟩

end Signed
end Policy

/-- One rerun book of wages. The parameter `d` is the yaw buffer. -/
structure Book (H : Head P) where
  n : ℕ+
  d : ℚ
  wing (b : Bool) : Rotor (bank H) (P.side b)

namespace Book

variable (e : Book H) (b : Bool)

abbrev scale := horizon (bank H) e.n

abbrev rig := (e.wing b).X

abbrev Q := H.counter b (e.rig b)

abbrev ray : ℚ →+ (e.Q b).Yaw := (e.wing b).ray

abbrev bump : (e.Q b).Yaw := (e.wing b).bonus e.n e.d

structure Posted (q : Policy H) (W : ℝ) : Prop extends q.Signed where
  spends (b : Bool) : (e.wing b).Spends (q.commission b) e.n
  run : 0 < e.d
  buffer : W < (e.d : ℝ) * e.scale

namespace Posted

variable [HaveLocale] {e} {q : Policy H} {W : ℝ} (s : e.Posted q W)
include s

lemma pocket : (e.wing b).a.Pocket q.A :=
  (s.spends b).pocket (s.toSigned.backed b) (wing_nonempty P b)

lemma eff {z} (h : 0 ≤ z) : (e.Q b).ledger.eff (e.ray b z) :=
  (s.pocket b).eff h

lemma diff : (e.Q b).ledger.eff (e.bump b - e.ray b e.d) :=
  ((s.spends b).metered (s.toSigned.backed b)).diff s.run.le

lemma live {x z} (h : XP.Live (P.side b) q.A x z) :
    (e.Q b).ledger.live x (e.ray b z) :=
  (s.pocket b).live h

lemma live_bump {x z} (h : XP.Live (P.side b) q.A x z) :
    (e.Q b).ledger.live x (e.ray b z + e.bump b) :=
  live_buffer (s.live b h) s.run.le e.n

lemma live_turn {x z} (h : XP.Live (P.side b) q.a x z) :
    (e.Q b).ledger.live x (e.ray b z) :=
  s.live b (live_mono h s.wider.le)

lemma bill (z) : (H.price b (e.rig b)).read (cost (e.ray b z)) =
    (z : ℝ) • (q.commission b).coupon e.n :=
  (s.spends b).bill (s.toSigned.backed b) s.relay.ordinary z

omit [HaveLocale] in
lemma pay_bump : (H.price b (e.rig b)).read (cost (e.bump b)) =
    fun _ => (e.d : ℝ) * e.scale :=
  (e.wing b).bill_bonus s.relay.ordinary _ _

end Posted
end Book

variable (r : ℕ → Book H)

structure Series (q : Policy H) (W : ℝ) : Prop where
  null : Null atTop (fun i => (r i).d)
  posted (i : ℕ) : (r i).Posted q W

lemma Policy.Signed.series [HaveLocale] {q : Policy H} (h : q.Signed) (W : ℝ) :
    ∃ r, Series r q W := by
  have wing (b) (n) := Rotor.exists_spends (h.backed b) n
  choose u hu using wing
  have hz : Null atTop (fun _ : ℕ => 0) := by
    unfold Null
    simp
  obtain ⟨d,hd,hs⟩ := runway (horizon_start (bank H)) (fun _ => horizon_pos ..) hz hz W
  exact ⟨fun i => ⟨start i,d i,fun b => u b (start i)⟩,hd,
    fun i => ⟨h,fun b => hu _ _,(hs i).1,(hs i).2.2.2⟩⟩

namespace Series
variable {r} {q : Policy H} {W : ℝ} (h : Series r q W)
include h

lemma signed : q.Signed := (h.posted 0).toSigned

lemma room {b x z} (hx : q.letAt b x z) :
    ∀ᶠ i in atTop, Room q.L q.j q.a b x z (r i).d :=
  h.signed.shelf.eventually_room h.signed.pos hx h.null

lemma income (b x z Ω) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ u, |u - z| ≤ 2 * (r i).d →
      |q.invoice b x u Ω - q.invoice b x z Ω| < ε :=
  h.null.earn (fun u => q.invoice b x u Ω) (continuous_xi ..).continuousAt he

end Series

end OAI.NumberTheory.Langlands.LatticeModifications.Cambist
