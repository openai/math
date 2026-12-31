module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Relay
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Receiving
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Bank.Payout
import OAI.NumberTheory.Langlands.LatticeModifications.Palm.GrantTrip

/-!
# Meal at the middle stop

The same license from *any* actual width; now as a function of the
pulse on the actual slot itself. This leaves us free to buy
sub-plaques without their being eligible back at the rank stop.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp

open ArithmeticIntersections Arith Supply Emission Rush XP Moray Filigree Wall _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Oriel
open AG AG.Space
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S}

variable {P : Pulp W} {G : Face} {mode : Seal.Mode}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {q : U.Branch V} {w : J → ℝ} {i : P.SeatPad U}
  [BookLaw] [Price.InitialAPI]

open _root_.Filter Ordnance.ChartBook

section

variable {pol : P.act.Polished} (m : P.Relay pol G q w i mode)
  {R : Roster} {X : Wall.Shape R} {A : Ordnance X} {book : A.ChartBook G}
  (p : P.Bank pol G mode book)

abbrev Relay.middles : book.Bounty (P.stopover pol G w V mode m.n) :=
  (Bounty.group V (fun j => p.localWidth (w j))).back m.link 1

lemma Relay.carries {T} (h : Bounty.Fleet V (fun j => p.localWidth (w j)) T) :
    Bounty.Carries (p.receive q w i) (m.middles p) (P.crossing pol G q w i mode m.n) (P.toll G) := by
  intro x a s b
  have e := (h.group_pays.isCharge a b).collect_comp
    (P.crossing pol G q w i mode m.n) m.link (P.toll G) 1
  rw [mul_one, ← m.split] at e
  exact e.symm

end

variable [W.Installed] [Payroll W]
  {D : Daylight S} {r : Reservoir} {c : Census}
  (m : P.Relay P.pol G q w i mode)
  (pay : WidthPayor W D r c)
  {g : Rise P.l Unit} {d : Diadem g}
  (z : g.Tags) (j : ℕ) (k : Crown d)

abbrev Relay.wage := m.middles (P.till z G j k mode)

variable {z j k}
  (E : P.Brief z G j k c)
  (far : q.Far w) [Desk W]

include pay E far

lemma Relay.carries_wage [BareLaw] (fit : (P.patch I).Fits ⊤ G P.face i) :
    Bounty.Carries (P.rankWage z G j k mode q w i) (m.wage z j k)
      (P.crossing P.pol G q w i mode m.n) (P.toll G) := by
  refine m.carries (T := _root_.OAI.NumberTheory.Langlands.LatticeModifications.tariff S.clock.totalDim) _
    (((E.viable.duty.finale far).shot E.ne fit).ink_fleet (bareLaw ..) ?_)
  filter_upwards [far.lim.eventually (eventually_ge_atTop 1)] with _ h
  rw [localWage _ h]
  exact pay.paysWidth E h (E.viable.duty.actDeck_terminal E.sub E.ne h) _

lemma Relay.meal [HaveLocale] [SealLaw] (panel : P.CoversPanel G)
    {s : Salon g} {σ : s.L.Seal} {K f} {o : P.toDonor.Opals} {a}
    (clear : s.pantry.Clear (o := P.out) D r K P.t G j f o) (al : s.L.Aligned f σ)
    (ha : a ∈ Set.Ioo 0 (s.pantry.rate D K)) (up : mode.up) :
    ∃ adm,
      Reception s.flare σ (P.l.trace Unit) 1 (f.coin P.l) a
        ((P.plate P.pol).buttons (hours w)) P.degree
        adm (m.wage z j k) ∧
      adm (f.coin P.l) (P.lights P.pol o (hours w)) := by
  refine pay.donorReception E panel m.actual clear al ha up ?_
  intro f' o' ok aligned
  have s : P.Assured P.pol G o' a :=
    fun act => pay.port.backing E.viable ha act ok
  refine Palm.trip_grant_back (m.trip s) ?_
  filter_upwards [far.lim.eventually (eventually_ge_atTop 1)] with _ h
  rw [localWage _ h]
  exact pay.grant E h (E.viable.duty.actDeck_terminal E.sub E.ne h) ok aligned ha mode mode

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp
