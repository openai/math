module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.FerryLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Passkey
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Slip

/-!
# Uniform width funds
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp

open ArithmeticIntersections Arith Supply Emission Couture Filter
open Rush _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Pair Illum DG

set_option backward.isDefEq.lazyProjDelta false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S}

variable {I J : Type} {U : UFrame I} {V : UFrame J}

variable {P : Pulp W} {pol : P.act.Polished} {c : Seal.Mode}
  {t : P.Tariff pol c} {G : Face} {i : P.SeatPad U}
  {b : U.Branch V} {w : J → ℝ} {z : G → ℂ} {L : ℝ}

structure Payload (P : Pulp W) (pol : P.act.Polished)
    (t : P.Tariff pol c) (G : Face) (z : G → ℂ) (L : ℝ) : Prop
    extends P.MayTake pol t G z L where
  duty : P.Duty pol
  ne : G.Nonempty

abbrev pilotGuide (P : Pulp W) (pol : P.act.Polished) :
    (P.hitch pol).Guide :=
  W.hall.guide P.seat.dress P.post (fun _ => P.turn.spec)

namespace Payload

variable [BareLaw] [Price.InitialAPI]
  (h : P.Payload pol t G z L)
  (far : b.Far w) (hi : (P.patch I).Fits ⊤ G P.face i)
include h far

omit [BareLaw] [Price.InitialAPI] in
lemma funds :
    ∀ᶠ j in V.f,
      ((P.film pol).terminal (bareDepot _ c) G P.face P.t (w j)).Funds z
        (L / P.toll G) (t.fee G P.face P.t (w j)) :=
  (far.lim.eventually (eventually_ge_atTop _)).mono fun _ r => (h.cap r).funds

include hi

lemma counter :
    t.Counter ⊤ ⊤ (P.seat.dials I) (P.plate pol).dials P.degree (P.patch I)
      G P.face (P.pose J) w (P.step pol b w) P.toll := by
  have e := h.duty.finale far
  refine ⟨e,?_,h.ne⟩
  obtain ⟨ci,f,cost⟩ := (e.shot h.ne hi).choir.stock (bareLaw _ c)
  have ready := cost.mono fun _ x => x.bench
  exact Lab.Venue.Purse.base ⟨ci,f,G.light _,ready⟩
    ⟨(far.lim.eventually (eventually_ge_atTop _)).mono fun _ r => (h.cap r).isCharge,
      _,h.funds far⟩
    ((orth G).tube_subset_ctube h.tube)

lemma slip :
    t.Slip (P.pilotGuide pol) P.seat.buttons (P.plate pol).dials P.degree G P.face b
      (fun _ => ()) (P.pose J) w i (P.toll G) :=
  ⟨h.duty.done (far.post (stageStep V)),(h.counter far hi).receipt hi⟩

variable [Theme.GrowLaw] [CableKit] [BookLaw]

lemma budget :
    FeeBudget ((bareDepot W.bg.N.op c).hub (P.seat.years I) G i)
      z (P.salary pol t G b w i) L := by
  have r := (h.counter far hi).receipt hi
  have p := r.funds (bareLaw _ _) ((orth G).tube_subset_ctube h.tube) (h.funds far)
  rw [div_mul_cancel₀ _ (P.toll_pos G).ne'] at p
  exact ⟨(r.through (bareLaw _ _)).isCharge,p⟩

end Payload
end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp
