module

public import OAI.NumberTheory.Langlands.LatticeModifications.Aura.Glow
public import OAI.NumberTheory.Langlands.LatticeModifications.Aura.Entry
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Literal

/-!
# Slotwise descent of the coupon

At the positive sticker, every eligible plaque coupon (actual sale)
is the product of two unary coupons via the actual merger of words.
We show that **each** of these two coupons is contained (up to
vanishing rank, in its own units) in the specialized ordinary cut.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Aura

open ArithmeticIntersections Arith Supply Anchor Almanac Solo Stay Stamp Cuisine.Tide ArithmeticShtukas Choreo Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Serre.Available.{0}]
  {W : Palace S}

variable {D : Daylight S} {P : Stay W} {a : S.QuakeShape} {t : Terrain P.l fun _ => a}
  {θ : Tune P.l a} {j : ℚ}
  {I : Type} {U : UFrame I} {d : Deck U}
  {m : (P.seat.script.theme I).Records}
  {z : Buoy I W.bg.N.op}

abbrev ordinary (P : Stay W) (m : (P.seat.script.theme I).Records) : Selections S P.out (Log I) :=
  fun i w => P.turn (m.plan i.1 w)

/-- Slotwise descent, for all eligible coupons. -/
structure Descent (P : Stay W) (t : Terrain P.l fun _ => a)
    (θ : Tune P.l a) (j : ℚ) (U : UFrame I) (m : (P.seat.script.theme I).Records)
    (z : Buoy I W.bg.N.op) : Prop where
  fees : ∀ᶠ i in (timing U).f, Proportionate (o := P.out) (fun _ => t) (post P θ m z) W.bg.gears i
  coupons (x) (c) :
    c.Valid (timing U) → Bilateral (view (actual P t θ j m z) x) (timing U) (ordinary P m) c

theorem Glow.descent (h : Glow W D)
    (scene : P.Scene t θ j D)
    (rank : (P.pulp t).RankDeck θ.pair.face d m)
    (focal : z.Focal (m.station U θ.pair.face))
    (high : (θ.dial j).High z.fare) :
    Descent P t θ j U m z := by
  have halo := h scene rank focal high
  refine ⟨halo.fees, fun x _ v => halo.bilateral ?_ (Set.mem_univ x) v⟩
  have sub : ∀ᶠ i in U.f, word P m z i ⊆ (d.tray i).sigils := by
    filter_upwards [rank.ok.tray, focal.allowed.valid] with i e u
    have names := rank.under.valid.tray_names i
    rw [← e] at names ⊢
    exact Badges.withZoom_mono (names.base_sub u)
  have checks := (rank.realize_ok scene.vi).checks d (Finset.Subset.refl _) rank.under.nonempty
  change ∀ᶠ i in U.f, Tests (o := P.out) (fun _ => t) (post P θ m z) (timing (d.epoch.inn i)) (ordinary P m)
  filter_upwards [d.epoch.eventually_iff.mp sub,checks] with i hs hi n
  exact (hs.and (hi n)).mono fun _ h w hw => h.2 w (hw.trans h.1)

end OAI.NumberTheory.Langlands.LatticeModifications.Aura
