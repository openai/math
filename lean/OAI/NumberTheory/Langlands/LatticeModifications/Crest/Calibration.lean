module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crest.Exposure
public import OAI.NumberTheory.Langlands.LatticeModifications.Crest.Sun
public import OAI.NumberTheory.Langlands.LatticeModifications.Crest.Shell
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Kernel
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Podium.Measure
import OAI.NumberTheory.Langlands.DoorPay
import OAI.NumberTheory.Langlands.Cloud.CloudShade

/-!
# Through-width calibration

Transport the physical width-`W` test in a wide sticker (`e ≥ W`) to a
Stereo miss estimate. The coupon, specialized twice, is seen on both lamps:
its fiscal stamp upstairs reduces to `faint (seal ...)` downstairs.

-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crest

open CategoryTheory.Langlands

open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
open scoped Ac

open Depths Cloud in
private lemma descend (A : Cloud) [QLinear A.C] [Wires.ExtensionKit.{0,0}] [A.Central]
    {d e : Size} (le : d ≤ e) {X : A.armor.B.N}
    (x : (A.lamp d e).Cut X) (y : (A.armor.lamp d).Cut X)
    (r : (A.W.down le (A.R.stored.orig X)).push ((A.widen e).sb x) = (A.widen d).sb y) :
    (A.shade le).Reduces x y := by
  change (A.reduce le X).push x = (A.broaden le).sub y
  apply (Aperture.faithful A.C e).sub_injective
  rw [(Aperture.exact A.C e).sub_push, ← (A.broaden_exact le).seq_sub]
  rw [A.widen_sb, A.widen_sb] at r
  exact r

open Supply Stereo

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {g : Foundry B S} {s : g.Shop} {p : Nat.Primes} {l : S.Scope p} {H : Fleet B.rates p}
  {m : Place.Actual B p} (h : m.Warranty s l H)
  (r : (m.script S).Record)

variable (d e : Size) (A : Tokens) (X : B.N.op)

attribute [local instance] Podium.minusQ

lemma widen_faint (x : (see h r d A X).cut) :
    m.toPodium.widen d ((see h r d A X).faint ((see h r d A X).seal x)) =
      m.toPodium.coin d.property g (see h r d A X).w (genRed d x) := by
  let z := see h r d A X
  let t := m.issuer h.polished
  let Y := (g.ribbon.v z.w).unop
  refine (congrArg (m.toPodium.widen d) (z.seal_badge x)).trans ?_
  refine (t.widen_special d (t.sys.ten.cyl Y x)).trans ?_
  erw [(t.issue d.property).sp_cyl]
  rfl

open scoped WindowOp

private lemma across (le : d ≤ e) (x : (see h r d A X).cut) :
    (m.A.op.shade le).Reduces
      ((m.toPodium.pay h.polished.back d e).holder.showCut
        ((m.toPodium.stamp h.polished.back h.tuned e.property (see h r d A X).w).sp
          (genRed e x)))
      ((see h r d A X).faint ((see h r d A X).seal x)) := by
  let b := h.polished.back
  let u := (see h r d A X).w
  let p := genRed e x
  have on := h.polished.full e.property (X := m.emb (B.wire S u)) p
  have cash := m.toPodium.pair_coin b h.tuned e.property u p on
  have L := (m.toPodium.gate b).pay_showCut d e cash
  have L' := (congrArg (m.A.op.widen e).sb L).trans ((m.A.op.widen e).sb_symm _ _)
  apply descend
  refine (congrArg _ L').trans ?_
  refine Eq.trans ?_ (widen_faint h r d A X x).symm
  rw [← genRed_up x (show d.val ≤ e.val from le)]
  exact (m.toPodium.coin_narrow d.property le g u on).symm

@[expose] section

abbrev booth (W e : ℝ) := h.plate.win.pay W e
abbrev slide (W e : ℝ) := (booth h W e).holder
abbrev Hood (W e : ℝ) :=
  (booth h W e).lamp.Shade (h.plate.actor.lamp (Cloud.normalize W))

end

variable {W E : ℝ} {S' : Hood h W E}

private lemma glow (ss : S'.Sound) : Glint S' (slide h W E) where
  sound := ss
  valid := (m.toPodium.gate h.polished.back).pay_valid
    (Cloud.normalize W) (Cloud.normalize E)
  sal := fun C => m.toPodium.clear h.polished.back h.polished.full E C
  tau := rfl

lemma through (ss : S'.Sound) (pos : 0 < W) (le : W ≤ E) (x : (look h r W A X).cut) :
    S'.Reduces ((slide h W E).showCut (((h.tape.spark r E).stamp (r.tray.base A)).red x))
      ((look h r W A X).faint ((look h r W A X).seal x)) := by
  have cmp : Cloud.normalize W ≤ Cloud.normalize E := by
    rw [Cloud.normalize_pos pos, Cloud.normalize_pos (pos.trans_le le)]
    exact le
  exact shade_irrel (m.A.op.shade_sound cmp) ss (across h r _ _ A X cmp x)

lemma slide_width (pos : 0 < W) : (slide h W E).width = W := by
  change (Cloud.normalize W).val = W
  rw [Cloud.normalize_pos pos]

omit [GenericKit] [Wires.ExtensionKit] [VelocityKit] in
private lemma fees {a f u k w : ℝ} (fp : 0 < f) (up : 0 < u) :
    a / w * k = a / (f * u) * (u * (f * k) / w) := by
  rw [← mul_div_assoc, div_mul_eq_mul_div, mul_left_comm u f, ← mul_assoc f u k]
  exact congrArg (· / w)
    (by rw [← mul_assoc, div_mul_cancel₀ _ (mul_pos fp up).ne'])

variable {y : ℕ → S.QuakeShape} (t : Terrain l y)

private lemma price_tag (pos : 0 < W)
    (up : 0 < t.unit B.gears (look h r W A X).w)
    (link : Smear (look h r W A X).shot (slide h W E)) (x : (look h r W A X).cut) :
    fog link (((h.tape.spark r E).stamp (r.tray.base A)).red x) * g.rank X =
      frost (h.tape.spark r E) t (H.ore S) (r.tray.base A) x W (link (r.tray.base A)) *
        (t.unit B.gears (look h r W A X).w * (look h r W A X).factor / W) := by
  let j := (h.tape.spark r E).stamp (r.tray.base A)
  have fe : j.factor = (B.fuel S).ribbon (look h r W A X).w :=
    m.toPodium.stamp_factor h.polished.back h.tuned (Cloud.normalize E).property _
  unfold fog frost Sight.factor
  rw [slide_width h pos, ← h.fuel, ← fe]
  exact fees j.pos up

variable [Dust.ChartKit]

lemma calibration
    (ss : S'.Sound) (pos : 0 < W) (le : W ≤ E)
    (on : (look h r W A X).On) (safe : SafeShot (look h r W A X).shot)
    (up : 0 < t.unit B.gears (look h r W A X).w)
    (link : Smear (look h r W A X).shot (slide h W E))
    {k} (read : S'.Reduces ((slide h W E).showCut (feesight link)) k)
    (x : (look h r W A X).cut) :
    (negative h r W A X).camera.miss ((look h r W A X).shot.toss k) (genRed W x) ≤
      frost (h.tape.spark r E) t (H.ore S) (r.tray.base A) x W (link (r.tray.base A)) *
        (t.unit B.gears (look h r W A X).w * (look h r W A X).factor / W) := by
  let z := look h r W A X
  change gap (z.shot.feed.pull (z.shot.toss k))
    (z.glare ((negative h r W A X).take (genRed W x))) ≤ _
  rw [(exposed h r A X pos).reduce, ← price_tag h r A X t pos up]
  exact sun on safe (glow h ss) (through h r A X ss pos le x) link read

end OAI.NumberTheory.Langlands.LatticeModifications.Crest
