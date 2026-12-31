module

public import OAI.NumberTheory.Langlands.LatticeModifications.MesaTail
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Beam
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Bank

/-!
# Appointment by a relay

Split direct into a rank-to-mid-donor crossing, then the remainder.
Meanwhile transport any pulse at the donor on the remainder.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp

open ArithmeticIntersections Arith Supply Emission Rush XP _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Filter _root_.CategoryTheory
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S}

variable {I J : Type} {U : UFrame I} {V : UFrame J}
  (P : Pulp W) (pol : P.act.Polished) (g : Face)

/-- Eligible donor pulse. -/
def Assured (o : P.toDonor.Opals) (a : ℚ) :=
  ∀ {I : Type} {U : UFrame I} {e : Deck U} {n w}, P.ActDeck g e n w →
    (P.lights pol o w).Backed U g a n ((P.plate pol).buttons w) P.degree

variable (b : U.Branch V) (w : J → ℝ) (i : P.SeatPad U) (c : Seal.Mode)

abbrev hours (w : J → ℝ) : StageIdx J → ℝ := w ∘ Sigma.fst

abbrev stopover (V : UFrame J) (c : Seal.Mode) (n) :=
  ((P.film pol).finalYears w).venue (stage V) c g n

abbrev crossing (n) :=
  (bareDepot W.bg.N.op c).emit (P.step pol b w) g i.data n

abbrev podsActual (o : P.toDonor.Opals) (a : ℚ) (j : J) :=
  (P.lights pol o (fun _ => w j)).gadget frame g a (P.terminal pol).data c

structure Relay where
  e : Deck (stage V)
  n : (P.script.theme (StageIdx J)).Records
  actual : P.ActDeck g e n (hours w)
  air : (P.step pol b w).Air (P.seat.dials I) ((P.plate pol).buttons (hours w))
    P.degree g i.data n (P.toll g)
  link : (P.stopover pol g w V c n).C ⟶ (Venue.mix V (fun j => P.window pol g c (w j))).C
  split : P.direct pol (bareDepot W.bg.N.op c) g b w i =
    P.crossing pol g b w i c n ≫ link
  trip {o a} : P.Assured pol g o a →
    BP.Trip c (railPath g) ((P.lights pol o (hours w)).gadget (stage V) g a n c)
      V (P.podsActual pol g w c o a) link 1

variable {P pol g b w i}

lemma Assured.oath [Dust.ChartKit] {o a} (s : P.Assured pol g o a)
    (h : P.Duty pol) (ne : g.Nonempty)
    (wide : ∀ᶠ j in V.f, 1 ≤ w j) (γ : TempoBand V) :
    Oath γ ((P.plate pol).buttons w) P.degree (P.target J) g P.face a (P.lights pol o w) :=
  ⟨fun u => s ⟨⟨ne, u.over.toUnder, u.covers⟩, u.ok, wide⟩,
    fun _ _ _ _ => P.aligns pol _ h.warm.ready⟩

variable [Theme.GrowLaw] [CableKit] [BareLaw] [TailLaw] [Dust.ChartKit]

theorem Duty.relay_boarded (h : P.Duty pol) (ne : g.Nonempty) (far : b.Far w)
    (hi : (P.patch I).Fits ⊤ g P.face i) :
    ∃ r : P.Relay pol g b w i c,
      (P.step pol b w).Boarded ((P.film pol).finalPatch (P.pose J)) i r.n := by
  have shot := (h.finale far).shot ne hi
  obtain ⟨γ, wall⟩ := shot.delivers.wall
  have boarded := shot.delivers.board
  have pad := shot.delivers.fits boarded wall
  have wide := (far.post (stageStep V)).lim.eventually (eventually_ge_atTop 1)
  let D := bareDepot W.bg.N.op c
  refine ⟨{
    e := _
    n := _
    actual := ⟨onDeck pad ne, pad.works, wide⟩
    air := shot.delivers.air boarded
    link := D.postlude _ ((P.film pol).finalPatch (P.pose J))
      (W := V) (Z := fun _ => frame) (.id _) g P.face (i.roll (staged b) _)
      ((P.film pol).finalPad V P.face (P.pose J))
    split := ?_
    trip := ?_ }, boarded⟩
  · unfold direct Film.direct Depot.sendOff
    rw [shot.delivers.eq (bareLaw ..) boarded, Category.assoc]
    rfl
  · intro o a ok
    have rows := (far.lim.eventually (eventually_ge_atTop 1)).mono fun _ h1 =>
      ok (h.actDeck_terminal (rankDeck hi ne).sub ne h1)
    exact TailLaw.trip wall.ground pad wall.fits wall.le shot.choir
      (ok.oath h ne wide γ) rows c c

theorem Duty.relay (h : P.Duty pol) (ne : g.Nonempty) (far : b.Far w)
    (hi : (P.patch I).Fits ⊤ g P.face i) :
    Nonempty (P.Relay pol g b w i c) := by
  obtain ⟨r,-⟩ := h.relay_boarded c ne far hi
  exact ⟨r⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp
