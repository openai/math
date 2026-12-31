module

public import OAI.NumberTheory.Langlands.LatticeModifications.Aura.Glow
public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Pavilion
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Checkout
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Clip

/-!
# Applying the coupon engine at the sticker

Uses the horizontal clearance (`Gig`).
Authenticate the stamp at the positive sticker: use a stationary
well in an actual campaign for this very trajectory, retaining the trays
of the deck and the trays of the records. Any halo coverage of all
such campaigns passes back literally to this stamp.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Aura

open ArithmeticIntersections Arith Supply Stereo Almanac Solo Stay Stamp Cuisine.Tide ArithmeticShtukas Choreo Gig Oasis

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {D : Daylight S}

def Run {B : Backdrop} (D : Daylight S) (o : Outpost B) {l : S.Scope o.p} {a : S.QuakeShape}
    {s : Script} (ask : Terrain l (fun _ => a) → s.Request) (g : Dial l a)
    (R : Set (l.RootDay a)) : Prop :=
  ∀ {I : Type} {U : UFrame I} {x : Well l a U s},
    x.Licensed D ask g → x.T = (fun _ => x.t) → (∀ i, g.σ < g.w i) →
    ∀ {k}, x.Orders g k →
      Halo (x.book o g k) x.d.epoch (x.stamp g k) x.t (g.price x.t k.fare) g.n R

variable {I : Type} {U : UFrame I}

abbrev desk (U : UFrame I) : U.Branch (timing U) := .left _ _

variable [HaveSun] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S} {P : Stay W} {a : S.QuakeShape} {t : Terrain P.l fun _ => a}
  {θ : Tune P.l a} {j : ℚ}
  {d : Deck U}
  {m : (P.seat.script.theme I).Records}
  {z : Buoy I W.bg.N.op}

theorem desk_lit [Theme.GrowLaw]
    {sched q} (h : Checkout D (θ.dial j) d P.face sched (desk U) (fun _ => t) t q)
    {s : Script} {ask : Terrain P.l (fun _ => a) → s.Request}
    (login : Login ask) {R} (run : Run D P.out ask (θ.dial j) R)
    (rk : (P.pulp t).RankDeck θ.pair.face d m)
    (focal : z.Focal (m.station U θ.pair.face))
    (high : (θ.dial j).High z.fare) :
    Lit P t θ j d m z R := by
  obtain ⟨n,e,lic⟩ := h.licence login rk.under rk.covers rk.ok
  have halo := run lic rfl h.slack ⟨Gig.clip focal (desk U).reindex (.of_forall e),high⟩
  unfold Well.book Well.cargo Well.stamp Well.zoom at halo
  dsimp only at halo
  have tr : (proceed d (desk U)).tray = fun i => d.tray i.1 :=
    (funext (proceed_sync rk.under.valid (desk U)).tray).symm
  rw [proceed_epoch rk.under,tr,← funext e] at halo
  exact halo

end OAI.NumberTheory.Langlands.LatticeModifications.Aura
