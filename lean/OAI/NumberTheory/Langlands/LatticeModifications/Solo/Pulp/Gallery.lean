module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Cruise
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Beam
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Funds
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Bom

/-!
# A paid gallery

Both sides of a single appointment, using one choice of torches.
From simultaneous backing, alignment and twinkles we obtain a trip.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Couture Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}

variable [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
open Rush XP


namespace Pulp

variable (P : Pulp W) (pol : P.act.Polished)
  (g : Face) (o : P.seat.Opals) (a : ℚ)

/-- Licensed narrow passage on any deck, both sides. -/
structure Gallery : Prop where
  rank {I : Type} {U : UFrame I} {d : Deck U} {m} :
    P.RankDeck g d m →
    (P.seat.lights o I).Backed U g a m (P.seat.dials I) P.degree
  donor {I : Type} {U : UFrame I} {d : Deck U} {m w} :
    P.ActDeck g d m w →
    (P.glimmer pol o w).Backed U g a m ((P.plate pol).buttons w) P.degree

abbrev pod (w : ℝ) (z : Seal.Mode) :=
  (P.glimmer pol o (fun _ => w)).gadget frame g a (P.terminal pol).data z

variable {P pol g o a}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
  {i : P.SeatPad U} {b : U.Branch V} {w : J → ℝ}

lemma Stairs.gallery {rate : Fare} (s : P.Stairs pol g o a rate)
    (h : P.Duty pol) (k : P.Gust pol) : P.Gallery pol g o a where
  rank d :=
    ⟨_, P.seat.funds o (d.age h.toAwake) ((k.loft s).brilliance d).lit⟩
  donor d :=
    ⟨_, P.funds pol _ (d.age h.toFits h.warm) (s.brilliance d).lit⟩

open Dust

variable [ChartKit]

lemma Gallery.oath (path : P.Gallery pol g o a)
    (h : P.Duty pol) (ne : g.Nonempty)
    {w : J → ℝ} (wide : ∀ᶠ j in V.f, 1 ≤ w j) (γ : TempoBand V) :
    Oath γ ((P.plate pol).buttons w) P.degree (P.target J) g P.face a (P.glimmer pol o w) := by
  have make : ∀ {d m}, Stand γ ((P.plate pol).buttons w) P.degree (P.target J) g P.face d m →
      P.ActDeck g d m w :=
    fun hd => ⟨⟨ne,hd.over.toUnder,hd.covers⟩,hd.ok,wide⟩
  exact ⟨fun hd => path.donor (make hd), fun _ _ _ _ => P.aligns pol _ h.warm.ready⟩

variable [W.Installed] [W.Equipped] [RankQuotients.{0}]

theorem Gallery.trip [PyreLaw] (path : P.Gallery pol g o a)
    (h : P.Duty pol) (far : b.Far w) (ne : g.Nonempty)
    (hi : (P.patch I).Fits ⊤ g P.face i) (c z : Seal.Mode) :
    BP.Trip c (railPath g) ((P.seat.lights o I).gadget U g a i.data z)
      V (fun j => P.pod pol g o a (w j) z)
      (P.direct pol (bareDepot W.bg.N.op c) g b w i)
      (P.toll g) := by
  have src := rankDeck hi ne
  have shot := (h.finale far).shot ne hi
  have big := far.post (stageStep V)
  obtain ⟨γ,wall⟩ := shot.delivers.wall
  have last := fun j he => path.donor (h.actDeck_terminal (e := w j) src.sub ne he)
  have take := shot.trip (t := P.seat.lights o I) (a := a) (P.glimmer pol o w)
    ⟨path.rank src, fun _ => (h.radiate big g o i.data _).1,
      γ, wall, path.oath h ne (big.lim.eventually (eventually_ge_atTop _)) γ⟩
    ((far.lim.eventually (eventually_ge_atTop 1)).mono last) c z
  exact take

end Pulp
end OAI.NumberTheory.Langlands.LatticeModifications.Solo
