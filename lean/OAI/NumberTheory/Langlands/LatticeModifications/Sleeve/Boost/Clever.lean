module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Boost
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Slate.Cleared.Porch
import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.WheelTint
import OAI.NumberTheory.Langlands.LatticeModifications.Keel.Tide

/-!
# Turning on both rails
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open Mandate
open scoped _root_.Topology

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {P : Site l y}
    {I : Type} {M : Machine I}

open Cuisine
variable {r : Cab M P}

namespace Boost

variable (m : Boost P) (J : UFrame ℕ) (b : Slate r)
    (sh : Shades r.lamp r.bare.lamp)

/-- Vertical rail signals. Need at each lit side. -/
structure Signals (a : Bool) : Prop where
  reserve : Tendsto (fun i => m.d i a) J.f (𝓝 0)
  pos : ∀ᶠ i in J.f, 0 < m.d i a
  winds : ∃ A L e, Wind (b.side a) J A L (m.plates r a) e sh ∧
    (∀ᶠ i in J.f, e i ≤ m.d i a) ∧
    ∀ᶠ i in J.f, XP.AimsAt (P.side a) A (m.axis i a) (m.Q i a).ledger.heading

/-- Geometry kit (minus income). -/
structure Daybreak (g : ℚ) : Prop where
  good : P.Good
  premium : 0 ≤ g
  healthy (a) : ∀ᶠ i in J.f, (m.Q i a).Healthy
  cleared : b.Cleared g
  signals (a) : (b.side a).lights → m.Signals J b sh a

/-- Pricing accuracy. -/
structure Quotes : Prop where
  dead {z a x u} : ¬Thick z → b.lease a x u → b.xi a x u z = 0
  close {z a x u} : Thick z → b.lease a x u → ∀ ε, 0 < ε →
    ∀ᶠ i in J.f, ∀ o : m.RoundAt i z, m.choose o →
      Quiet (m.d i a) u (m.earn o a x) ε ∧ |m.earn o a x u - b.xi a x u z| ≤ ε

namespace Daybreak
variable {m J b sh} {g : ℚ}
    (w : m.Daybreak J b sh g)
    {a : Bool} {x : Qty} {u : ℚ}

include w

lemma neutral (hx : (P.side a).White x) : ∀ᶠ i in J.f, (m.Q i a).ledger.live x 0 := by
  filter_upwards [w.healthy a] with i good
  refine good.live_hor hx.supports hx.nonneg ?_
  obtain ⟨_,k⟩ := hx.positive (P.s.slot a) (by rw [w.good.slot_side]; simp)
  rintro rfl
  exact lt_irrefl _ k

lemma yaw (h : (b.side a).turn x u) :
    ∀ᶠ i in J.f, (m.Q i a).ledger.live x (m.axis i a u) := by
  by_cases light : (b.side a).lights
  · obtain ⟨_,_,_,win,_,aim⟩ := (w.signals _ light).winds
    exact aim.mono fun _ k => k.live (win.laminate.live (w.cleared.lit h light))
  · obtain ⟨hx,rfl⟩ := w.cleared.dark h light
    simpa only [map_zero] using w.neutral hx

private lemma open_rail {A L e} (light : (b.side a).lights)
    (win : Wind (b.side a) J A L (m.plates r a) e sh)
    (hu : XP.Live (P.side a) (b.side a).aperture x u) :
    ∀ᶠ i in J.f, ∀ t, Room (m.d i a) u t → XP.Live (P.side a) A x t := by
  have s : Tendsto (fun i => u + 2*m.d i a) J.f (𝓝 u) := by
    simpa using (((w.signals a light).reserve.const_mul 2).const_add u)
  filter_upwards [s.eventually (gt_mem_nhds (win.laminate.margin hu))]
    with i k t h using ⟨hu.white,h.1,h.2.trans (le_of_lt k)⟩

lemma opens (h : b.lease a x u) :
    ∀ᶠ i in J.f, ∀ t, Room (m.d i a) u t →
      (m.Q i a).ledger.live (net P a x g) (m.axis i a t) := by
  have light := w.cleared.light h
  obtain ⟨_,_,_,win,_,aim⟩ := (w.signals _ light).winds
  filter_upwards [aim,w.open_rail light win ((w.cleared.runway h).live w.good)]
    with i j k t ht using j.live (k t ht)

private lemma onSlots (safe : Runway P g a (b.side a).aperture x u)
    (ap : 0 ≤ (b.side a).aperture) :
    XP.Live (P.side a) (b.side a).aperture (x.onSlots {P.s.slot a}) u where
  white := w.good.wing a ▸ Slots.white safe.white _
  nonneg := safe.nonneg
  le := by
    refine safe.bound.trans ((sub_le_self _ (mul_nonneg ap w.premium)).trans ?_)
    apply le_of_eq
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun c hc => ?_)
    unfold Qty.onSlots
    rw [w.good.slot a hc,ite_eq_left (Finset.mem_singleton_self _)]

lemma warm (k : m.Quotes J b) : m.Warm J b sh where
  dim := w.cleared.dim
  yaw := w.yaw
  supports h := by
    obtain ⟨_,f⟩ := (w.yaw h).exists
    exact f.1
  light := w.cleared.light
  white h := (w.cleared.runway h).white
  dead := k.dead
  close := k.close
  lit a l := by
    obtain ⟨_,_,_,win,le,aim⟩ := (w.signals _ l).winds
    exact ⟨_,_,_,win,aim,(w.signals _ l).reserve,le,fun h => w.cleared.lit h l,
      fun h => w.open_rail l win (w.onSlots (w.cleared.runway h) win.laminate.pos.le)⟩

end Daybreak

/-- Fixed income curve: continuous is quiet. -/
lemma quiet_at {u : ℚ} {f : ℚ → ℝ} (ct : ContinuousAt f u)
    {d : ℕ → ℚ} (t : Tendsto d J.f (𝓝 0)) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ i in J.f, Quiet (d i) u f ε := by
  obtain ⟨l,r,⟨lu,ur⟩,k⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (ct (Metric.ball_mem_nhds _ pos))
  have a : Tendsto (fun i => u + 2*d i) J.f (𝓝 u) := by
    simpa using (t.const_mul 2).const_add u
  have b : Tendsto (fun i => u - 2*d i) J.f (𝓝 u) := by
    simpa using tendsto_const_nhds (x := u) |>.sub (t.const_mul 2)
  filter_upwards [b.eventually (lt_mem_nhds lu),a.eventually (gt_mem_nhds ur)]
    with i L R w _ p q
  have : dist (f w) (f u) < ε := k ⟨L.trans_le p,q.trans_lt R⟩
  simpa only [Real.dist_eq] using this.le
