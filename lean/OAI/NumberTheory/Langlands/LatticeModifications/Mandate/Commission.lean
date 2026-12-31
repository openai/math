module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Weather
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Post
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.CallKit.Call
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Orchestra

/-!
# Activation from the Kit layers

The canon is not unconditional: its inputs have to license actual-era
activation and also the authority of the census and sovereign across all
eligible peak regimes. And they include service.
We bind together the various Kit layer solvers to activate the canon,
closing the economic approvals to appointments and dispatch.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

open CategoryTheory.Langlands

open Wall Supply

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {P : Site l y}

open Lander Author Filter PIT Peak Ministry Clerk Lighthouse
open scoped Ac

variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  [AppointsKit] [DriveLaw] [DispatchKit] [UnaryLaw]
  [TreasuryKit] [AuraKit] [Wizard] [Iris.Orchestra]

variable [Bunker.EstateAPI l.ground]
  {A : Ac.{0}} [Tensor A] {E : Costumer A} {s : Script} {T : Plate l E s}
  {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]
  {V : Vocalist R p C} {x : Tape T V.vox}
  {c : Census} {g : Sovereign} (sp : Dispatch.Spicy l)
  (hc : c.Basic) (rg : g.Reigns) (vg : g.Vantage)

include sp hc rg vg

theorem Year.Live.active {I : Type} {U : UFrame I} {b : Album x U} {a : Year b P}
    (ha : a.Live) (vet : Vetting b.H V.vox)
    (svc : Worth.Service b.H l g) (bay : Bay.Stock b.H l)
    {dim} (pk : x.Packed b.H (c.emblem l) dim) (f : b.Folio (c.emblem l)) :
    a.Active c g := by
  have warm := pk.house.toWarm
  have m := ha.matinee warm f
  refine ⟨m,m.start.prelude fun q h => ?_⟩
  have y' := m.ready h sp vet hc rg vg pk.civil warm pk.toStock pk.licenses
  obtain ⟨F,display⟩ := y'.display
  have wing : (wing a.cab.wheel P.s true).F = P.side true :=
    a.cab.side ha.good true
  exact y'.issue
    (svc.economy h.accept y'.turn y'.savory display)
    (fun r aura => Iris.Orchestra.play a _ q bay pk.civil pk.clear ha h display
      (Still.prints_single a.stay true
        (by rw [wing]; exact (P.side_sub true).trans display.prints.sub)
        (by rw [wing]; exact ha.good.slot_side true))
      r.vetted r.operational.stable r.bank aura r.economy.detector)
    ((bay.goods _).yew display _ y'.turn.valid.air)
    ((bay.goods _).plane display q.e.toAirspace.balanced ha.good.sane)

/-- To call the canon via solver kits. -/
theorem commission {H : Fleet R p}
    (vet : Vetting H V.vox) (svc : Worth.Service H l g) (bay : Bay.Stock H l)
    {dim} (pk : x.Packed H (c.emblem l) dim)
    (folio : ∀ {I : Type} {U : UFrame I} (b : Album x U), b.H = H → U.CI →
      1 ≤ b.W → (∀ i, b.W ≤ b.e i) → Tendsto b.e U.f atTop → b.Folio (c.emblem l)) :
    Canon x H c g where
  every := by
    intro I U b y P a he ha
    subst H
    obtain ⟨_,clear,_⟩ := ha.clear
    exact Year.Live.active sp hc rg vg ha vet svc bay pk
      (folio b rfl ha.ci ha.w clear.booked.high clear.booked.deep)

end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
