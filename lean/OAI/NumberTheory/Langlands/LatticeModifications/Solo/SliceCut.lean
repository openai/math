module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Slice
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Dart
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Relay.Meal
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Port.Fresh
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.High

/-! # Two helpings

Choose a width receipt simultaneously for the smaller and larger palettes,
to serve a small slice.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Rush XP Moray Filigree Wall _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Oriel _root_.Filter
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S}
  [W.Installed] [Desk W]
  [DayLaw] [BookLaw] [SealLaw] [WhAPI] [BureauAPI] [TileAPI] [ReceptionAPI]
  {D : Daylight S} {r : Reservoir} {c : Census}

open Pulp

private lemma helpings
    {P : Pulp W} {g : Rise P.l Unit} {z : g.Tags} {d : Diadem g}
    {k : Crown d} {G₀ G : Face} {j : ℕ} {a : ℚ} {mode : Seal.Mode}
    {s : Salon g} {σ : s.L.Seal} {K : Set S.clock.Color} {f : S.FanMap}
    (port : Port W D r c)
    (E : P.Brief z G j k c) (thin : P.Thin G₀ G)
    {I : Type} {U : UFrame I} {e : Deck U} {m w}
    (slim : P.ActDeck G₀ e m w)
    (admits : (((P.film P.pol).years w).stage U).Admits mode G₀ G m)
    {o} (ok : s.pantry.Clear (o := P.out) D r K P.t G₀ j f o)
    (ha : a ∈ Set.Ioo 0 (s.pantry.rate D K))
    {p : (d.A.alcove (P.gauge z G)).Bounty (((P.film P.pol).years w).venue U mode G m)}
    (table : ∀ {K' o'}, s.pantry.Clear (o := P.out) D r K' P.t G j f o' →
      ∀ {a'}, a' ∈ Set.Ioo 0 (s.pantry.rate D K') →
      ∃ adm, Reception s.flare σ (P.l.trace Unit) 1 (f.coin P.l) a'
        ((P.plate P.pol).buttons w) P.degree adm p ∧ adm (f.coin P.l) (P.lights P.pol o' w)) :
    SmallSlice s.flare G₀ (P.l.trace Unit) (f.coin P.l)
      (P.lights P.pol o w) ((P.plate P.pol).buttons w) P.degree p := by
  obtain ⟨K', cove⟩ := Cove.exists_cove E.ordinary E.slots ok.pins E.fit
  obtain ⟨o', ok', rich⟩ := port.fresh ok.toGate cove f
  obtain ⟨_, a'⟩ := Set.nonempty_Ioo.mpr (s.pantry.rate_pos D K')
  refine received_slice thin.sub thin.slots admits (port.backing E.viable ha slim ok) ?_
    (table rich a')
  intro y hy
  have u := upper_live ok.toCove.ne (s.pantry.rate_pos D K) hy
  exact ⟨u.mono fun _ => port.matchTorch E.viable ok ok' slim,
    u.mono fun _ => port.matchTorch E.viable ok' ok slim⟩

variable [Payroll W] [W.Equipped] [Gusts W]
  [Theme.GrowLaw] [CableKit] [BareLaw] [TailLaw] [Dust.ChartKit] [RankQuotients.{0}]
  [Price.InitialAPI] [Leap]

theorem Payor.mesaSlim (pay : Payor W D r c) (l : Lace W c) :
    MesaSlim W D r c := by
  constructor
  · intro P g z d k G₀ G j a mode s σ K f E panel I J U V q w far i fit o punch al ha up thin _
    have duty := E.viable.duty
    have fit₀ := thin.fits fit
    have E₀ := thin.brief E
    obtain ⟨m, b⟩ := duty.relay_boarded mode E.ne far fit
    have slim : P.ActDeck G₀ m.e m.n (hours w) :=
      ⟨⟨E₀.ne, m.actual.under, fun _ p => thin.sub.trans (m.actual.covers _ p)⟩,
        m.actual.ok, m.actual.wide⟩
    have shot := (duty.finale far).shot E.ne fit
    have shot₀ := (duty.finale far).shot E₀.ne fit₀
    have law := bareLaw W.bg.N.op mode
    have gate := Shift.Delivers.middle_gate law shot₀.delivers shot.delivers
      (Shift.Fires.end_gate law shot₀ shot thin.sub thin.slots (l.reaches E thin mode far)) b
    have air₀ := shot₀.delivers.air b
    rw [E₀.toll, ← E.toll] at air₀
    have shine : Shine (P.step P.pol q w) (P.seat.dials I)
        ((P.plate P.pol).buttons (hours w)) P.degree G₀ a (P.seat.lights o I)
        (P.lights P.pol (o.visit P.turn) (hours w)) i.data m.n (P.toll G) :=
      ⟨air₀, pay.port.rankBacking E.viable ha (rankDeck fit₀ E₀.ne) punch,
        pay.port.backing E.viable ha slim punch,
        (duty.radiate (far.post (stageStep V)) G₀ o i.data _).1⟩
    intro _ _ _ _ _ _ _ _
    exact fee_slice thin.sub thin.slots shine m.air E.toll up
      (helpings pay.port E thin slim gate.admits punch ha fun ok _ apos =>
        m.meal pay.toWidthPayor E far panel ok al apos up)
      (m.carries_wage pay.toWidthPayor E far fit)
      (pay.pays E far fit mode)
  · intro P g z d k G₀ G j a mode s σ K f E panel H h e m act o ok al ha up thin _
    exact (helpings pay.port E thin (thin.act E act) (l.orient E thin mode h act).admits ok ha
      fun clear _ apos => pay.reception E panel h act clear al apos up).fee

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
