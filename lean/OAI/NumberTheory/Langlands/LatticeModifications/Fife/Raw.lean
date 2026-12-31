module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Horn
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Stairs
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Coat
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Permit
import OAI.NumberTheory.Langlands.LatticeModifications.KH.Seal

/-!
# One stamp, two prices

At a horizontal seat, fix an appointment at an actual donor.
Take a physical piece (an opal) on the seat, with the credential
that its image at the donor turns out to be a point piece.

The price is the point rent. We get this for every deck, in two
ways: from normalized raw rank (directly from the stamp credential)
and from the active price system at the donor (via Kiosk shining,
`Coat`). The stamp credential keeps the blot fixed; exact center
can vary, but this doesn't change rent.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fife
open ArithmeticIntersections Arith Solo Supply KH Filter
open scoped _root_.Topology

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] {W : Palace S}
  {P : Pulp W} {g : Face} {j : ℕ} {a : ℚ} {o : P.seat.Opals}

structure Prices (pol : P.act.Polished) (g : Face) (a : ℚ) (o : P.seat.Opals)
    (fare : Pulp.Fare) : Prop where
  raw {I : Type} {U : UFrame I} {d : Deck U} :
    P.OnDeck g d →
    ∀ {x b}, XP.Live g a x b → 0 < b →
      ∀ {A n}, Tier d g 3 x A n →
      Tendsto (fun i => rk (o b (glyph d A i)) / P.t.unit W.bg.gears (glyph d A i))
        U.f (𝓝 (fare x b))
  low {I : Type} {U : UFrame I} {d : Deck U} {m w} :
    P.ActDeck g d m w →
    Podium.Shine 0 (P.glimmer pol o w) U g a m S.clock.totalDim fare

variable [Serre.Available.{0}] {D : Daylight S} {c : Census}

lemma prices (fit : P.Fits) {h : P.act.Warranty W.shop P.l (W.fleet P.p)}
    (p : Permit D c h) (coat : Coat D h) (horn : P.Horn D g j a o) :
    ∃ fare, Prices (P := P) h.polished g a o fare := by
  obtain ⟨z,wax⟩ := horn.wax
  refine ⟨fun _ b => z.rent b, ?_, ?_⟩
  · intro I U d here x b live pos A n tier
    obtain ⟨φ,rfl,m,r⟩ := wax here.under here.covers
    have season := (fit.fits.const U).seasonIn d.epoch
    have hraw := p.sticker_rank m here.under.valid (season.mono here.sub)
      tier.load live pos (fun _ => P.gift o) (r live pos (tier.drop (Nat.zero_le _)))
    exact hraw.congr fun i => congrArg (· / _) (P.turn.rk_app _)
  · intro I U d mn w here
    obtain ⟨φ,rfl,m,r⟩ := wax here.under here.covers
    let v : Stay h.plate U P.y :=
      ⟨⟨d,fun _ => P.t,P.t,P.face,g,
        .of_forall fun _ => fit.fits, fit.fits,
        fit.fits.legal.climate (.of_forall fun _ => rfl),
        (fit.fits.const U).seasonIn d.epoch,
        here.under,here.covers,here.sub,_,m.slots⟩,mn,here.ok⟩
    refine coat v (fun _ => P.gift o) m here.wide ?_ r 0
    intro i w
    change P.turn (o 0 w) = ⊥
    rw [horn.zero,P.turn.app_bot]

end OAI.NumberTheory.Langlands.LatticeModifications.Fife
