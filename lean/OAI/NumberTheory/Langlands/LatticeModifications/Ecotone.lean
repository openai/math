module
public import OAI.NumberTheory.Langlands.LatticeModifications.Solara.Wallet
public import OAI.NumberTheory.Langlands.LatticeModifications.Entry
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Vacancy
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.SlotReady.Slot

/-!
# Backing tickets at a Dais appointment

Given `Ticketed`: recipe servicing all windows.
Here we back one segment on condition of credits through a market.

Also: slot qualifications for the full slate inventories.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
set_option autoImplicit false

open ArithmeticIntersections Arith Supply Solo Wall AG AG.Space Plaza

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S} {I : Type} {U : UFrame I}
  {D : Daylight S} {r : Reservoir}


namespace Solara

omit [HaveSun] [GenericKit] [Wires.ExtensionKit] [VelocityKit] [Reamp] [Serre.Available] in
lemma Pass.always {p} (l : S.Scope p) [HaveLocale]
    (x : S.FanMap) (Ω) : Pass x Ω (fun _ => True) := by
  intro g _
  apply subset_closure
  obtain ⟨_,h⟩ := x.exists_shift l g⁻¹
  exact ⟨_,h,trivial⟩

end Solara

namespace Dais.Topic

open Moray TraceCharge Solara

variable {q : Topic W}

omit [Reamp] [Serre.Available] in
lemma Licensed.slot_full (h : q.Licensed D) {j : ℕ} (sub : q.s.G j ⊆ q.P.face) :
    SlotReady q.p q.g (q.s.G j) j q.s.zone where
  viable := h.viable
  sub := sub
  ordinary := h.safe.cusp.ordinary
  cove := h.safe.slate.cove h.safe.cusp j
  basis := h.safe.slate.basis q.g j

variable {i : q.Pad U} {R : q.Recipe i}

omit [VelocityKit] in
lemma station_alter (s₀ : Salon q.g) (a₀) (s : Salon q.g) (a) :
    (q.station s₀ a₀ i R).alter s a = q.station s a i R :=
  rfl

variable {C : Worth.Patch S} {c : Census}
  {Q : (q.g.shape q.g.base).Center} {s : Segment Q} {a : ℚ}

variable [ChowBM q.roster.k] [Biv (Space q.roster.k)] [Good (pt q.roster.k)]
  [AG.Orientation q.roster.k]
  [MarkActionLaws q.roster.p q.roster.k q.roster.n q.roster.E]
  [ChainOrientation q.roster.p q.roster.k q.roster.n q.roster.E]
  [TileOrientation q.roster.p q.roster.k q.roster.n q.roster.E]
  [WTProgram q.roster] [ChartChow q.roster.k]

/-- Use at any ticketed appointment. To get a family of backed tickets:
apply with the same station parameters `sal₀ a₀` at each segment. -/
lemma Ticketed.ecotone (h : q.Ticketed D r C i R)
    (sal₀ : Salon q.g) (a₀)
    (port : Port W D r c)
    (valid : s.request.Valid) (t : Token s)
    (window : q.Window D r t.salon a)
    (festival : t.salon.flare.Festival r)
    {market} (tides : FieldSetup.Tides market)
    (front : s.v.front ⊆ market)
    {Ask : Bool → S.FanMap → Prop}
    (credit : ∀ b (w : S.FanMap), w.front ⊆ market → Ask b w →
      (q.station t.salon a i R).Has D r b w)
    (x : Ask true s.v) :
    ∃ o, Ticket.Backed (H := q.station sal₀ a₀ i R) ⟨t,a,o⟩ D r C (Ask false) := by
  obtain ⟨⟨w,o⟩,hy⟩ := (h.serves window).toSite.vacancy port false
  exact Token.wallet (q.station sal₀ a₀ i R) t valid (h.serves window) festival
    ⟨w,o,hy⟩ tides front credit x

end Dais.Topic

end OAI.NumberTheory.Langlands.LatticeModifications
