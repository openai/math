module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Payor
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Snap.YearInk

/-!
# Authentication of marker prices

* `widthWage`: literally bounty of badge photo. Record the pose and
  Shutter criteria (`Accredited`).
* `rankWage`: prices really recall the above Shutter prices
  through direct (any admissible representatives), entire chip
  and made, not just a numerical budget.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Rush Wall _root_.Filter
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S} [W.Installed] [Payroll W]
  {D : Daylight S} {r : Reservoir}

namespace Pulp
variable (P : Pulp W) {g : Rise P.l Unit}
  (z : g.Tags) (G : Face) (j : ℕ) {d : Diadem g} (k : Crown d) (c : Census)

structure Accredited {H : ℝ} (h : 1 ≤ H) (e : Deck frame)
    (m : (P.script.theme Index).Records) : Prop where
  brief : P.Brief z G j k c
  ci : frame.CI
  range : (P.slot.booth h).Range
  pose : P.badge z G j k h e m = (P.slot.snap h P.t e m).joint j G (k.table z)
  admitted : (P.badge z G j k h e m).Admitted (c.emblem P.l)

/-- The receipt for any marker prices at rank made through this appointment. -/
structure Receipt {I J : Type} {U : UFrame I} {V : UFrame J}
    (q : U.Branch V) (w : J → ℝ) (i : P.SeatPad U) : Prop where
  recalls (mode) : (P.rankWage z G j k mode q w i).Recalls V
    (P.direct P.pol (bareDepot W.bg.N.op mode) G q w i)
    P.vol (fun t => (P.till z G j k mode).localWidth (w t))
  reads : ∀ᶠ t in V.f, ∃ h : 1 ≤ w t,
    P.Accredited z G j k c h {(P.terminal P.pol).card} (P.terminal P.pol).data ∧
    ∀ mode, (P.till z G j k mode).localWidth (w t) =
      P.widthWage z G j k mode h {(P.terminal P.pol).card} (P.terminal P.pol).data

end Pulp

variable {P : Pulp W} {g : Rise P.l Unit}
  {z : g.Tags} {G : Face} {j : ℕ} {d : Diadem g} {k : Crown d} {c : Census}

omit [Reamp] in
theorem WidthPayor.accredited (pay : WidthPayor W D r c)
    (E : P.Brief z G j k c) {H : ℝ} (h : 1 ≤ H) {e m}
    (act : P.ActDeck G e m (fun _ => H)) :
    P.Accredited z G j k c h e m where
  brief := E
  ci := by unfold frame UFrame.bindConst; infer_instance
  range := P.slot.booth_range h
  pose := congrArg (fun book =>
      (P.slot.snap h P.t e m).capture j ((k.table z).stage G _ book))
    (k.chamber E.ordinary z G _).symm
  admitted := (pay.issued E h act).admitted

theorem Payor.receipt [Desk W] (pay : Payor W D r c)
    (E : P.Brief z G j k c)
    {I J : Type} {U : UFrame I} {V : UFrame J} {q : U.Branch V}
    {w} (far : q.Far w) {i : P.SeatPad U} (fit : (P.patch I).Fits ⊤ G P.face i) :
    P.Receipt z G j k c q w i where
  recalls := pay.recall E far fit
  reads := (far.lim.eventually (eventually_ge_atTop 1)).mono fun _ h =>
    ⟨h, pay.accredited E h (E.viable.duty.actDeck_terminal E.sub E.ne h),
        fun mode => Pulp.localWage mode h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
