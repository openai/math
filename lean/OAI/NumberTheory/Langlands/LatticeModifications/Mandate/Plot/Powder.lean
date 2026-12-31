module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Schedule
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Treasury
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Grant
public import OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse.Wizard
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Warranty
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Broadcast
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Site.Rotation
public import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Yew
public import OAI.NumberTheory.Langlands.LatticeModifications.Bay.PlaneLaw

/-!
# Plot activation output

A plot, even without preparing any paired appointment or posting any
roles, has its own economics receipts working at all widths.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

open Wall Supply

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {P : Site l y}

open PIT Peak Clerk Lighthouse
variable [Serre.Available.{0}] {I : Type} {M : Machine I}

structure Plot.Powder (q : Plot P) (r : Cab M P) (c : Census) : Prop where
  good : P.Good
  head : q.H.Good c
  path : q.T.Good
  pos : 0 < Worth.mass q.Ω q.Ω
  outlook : q.Outlook
  turn : Worth.Turn P.t P.F q.e P.feather.paint
  receives : (q.Q r).Receives P.feather.paint q.σ.Selected (Allows c P)
  grant : Grant (q.Q r) P.feather.paint q.σ.Selected
  aura : Aura (q.Q r) P.feather.paint
  parity : Parity (q.Q r) P.feather.paint
  wind : Iris.Wind q.e.toAirspace q.e.P (Iris.broadcast S c)
  warranty : Iris.Warranty (Iris.broadcast S c) r q.e
  yew : Bay.YewLaw r.wheel r.D r.Z
  plane : Bay.PlaneLaw r.wheel r.D r.Z

lemma Plot.Powder.sells {q : Plot P} {r : Cab M P} {c} (a : q.Powder r c)
    {R : Turret} {f : Ministry.Frame q.Ω R} (ok : f.Good) :
    ∃ u, q.Sold r f u :=
  Classical.skolem.mp fun k => (q.Q r).permit a.receives.economy ok k

end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
