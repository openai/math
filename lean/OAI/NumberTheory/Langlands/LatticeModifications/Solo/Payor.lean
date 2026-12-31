module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Brief
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Port.Gas
public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.GrantFee
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Salary
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Recall

/-!
# Policy

Activation at qualified unary slots of any viable appointment, at any
width or at rank.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Rush XP Moray Filigree Wall AG _root_.Filter
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]

variable (W : Palace S) [W.Installed] [Payroll W]
  (D : Daylight S) (r : Reservoir) (c : Census)

namespace PayRules

abbrev Issued : Prop :=
    ∀ {P : Pulp W} {g : Rise P.l Unit} {z : g.Tags} {d : Diadem g}
    {k : Crown d} {G : Face} {j : ℕ},
    P.Brief z G j k c → ∀ {H : ℝ} (h : 1 ≤ H) {e m},
    P.ActDeck G e m (fun _ => H) →
    (P.badge z G j k h e m).Issued (c.emblem P.l)

abbrev Grant : Prop :=
    ∀ {P : Pulp W} {g : Rise P.l Unit} {z : g.Tags} {d : Diadem g}
    {k : Crown d} {G : Face} {j : ℕ},
    P.Brief z G j k c → ∀ {H : ℝ} (h : 1 ≤ H) {e m},
    P.ActDeck G e m (fun _ => H) →
    ∀ {M : Pantry g} {K f o}, M.Clear (o := P.out) D r K P.t G j f o →
    ∀ {σ}, M.L.Aligned f σ → ∀ {a}, a ∈ Set.Ioo 0 (M.rate D K) →
    ∀ mode mode', Palm.Grant mode (P.widthWage z G j k mode h e m)
      ((P.lights P.pol o (fun _ => H)).gadget frame G a m mode')
      (tariff S.clock.totalDim)
      (Palm.fares d.A (P.gauge z G) M.L.weave σ (f.coin P.l))

abbrev RankGrant : Prop :=
    ∀ {P : Pulp W} {g : Rise P.l Unit} {z : g.Tags} {d : Diadem g}
    {k : Crown d} {G : Face} {j : ℕ},
    P.Brief z G j k c →
    ∀ {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V} {w : J → ℝ},
    b.Far w → ∀ {i : P.SeatPad U},
    (P.patch I).Fits ⊤ G P.face i →
    ∀ {M : Pantry g} {K f o}, P.Punch D r M K G j f o →
    ∀ {σ}, M.L.Aligned f σ → ∀ {a}, a ∈ Set.Ioo 0 (M.rate D K) →
    ∀ mode mode', Palm.Grant mode (P.rankWage z G j k mode b w i)
      ((P.seat.lights o I).gadget U G a i.data mode') (tariff S.clock.totalDim)
      (Palm.fares d.A (P.gauge z G) M.L.weave σ (f.coin P.l))

abbrev Pays : Prop :=
    ∀ {P : Pulp W} {g : Rise P.l Unit} {z : g.Tags} {d : Diadem g}
    {k : Crown d} {G : Face} {j : ℕ},
    P.Brief z G j k c →
    ∀ {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V} {w : J → ℝ},
    b.Far w → ∀ {i : P.SeatPad U},
    (P.patch I).Fits ⊤ G P.face i →
    ∀ mode, (P.rankWage z G j k mode b w i).Pays (tariff S.clock.totalDim)

abbrev Payout : Prop :=
    ∀ {P : Pulp W} {g : Rise P.l Unit} {z : g.Tags} {d : Diadem g}
    {k : Crown d} {G : Face} {j : ℕ},
    P.Brief z G j k c →
    ∀ {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V} {w : J → ℝ},
    b.Far w → ∀ {i : P.SeatPad U},
    (P.patch I).Fits ⊤ G P.face i →
    ∀ {mode} [BM (Space (P.l.roster Unit).k)] [WTProgram (P.l.roster Unit)] {x n e},
    WTProgram.State d.A (P.gauge z G) x n e →
    ∀ y (t : P.Tariff P.pol mode),
      (∀ {H} (h : 1 ≤ H),
        (P.widthWage z G j k mode h {(P.terminal P.pol).card}
          (P.terminal P.pol).data).income x n e y = t.fee G P.face P.t H) →
      (P.rankWage z G j k mode b w i).income x n e y =
        P.vol⁻¹ • P.salary P.pol t G b w i

abbrev Recall : Prop :=
    ∀ {P : Pulp W} {g : Rise P.l Unit} {z : g.Tags} {d : Diadem g}
    {k : Crown d} {G : Face} {j : ℕ},
    P.Brief z G j k c →
    ∀ {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V} {w : J → ℝ},
    b.Far w → ∀ {i : P.SeatPad U},
    (P.patch I).Fits ⊤ G P.face i →
    ∀ mode, (P.rankWage z G j k mode b w i).Recalls V
      (P.direct P.pol (bareDepot W.bg.N.op mode) G b w i)
      P.vol (fun t => (P.till z G j k mode).localWidth (w t))

end PayRules

/-- Width-only part of payment policy. -/
structure WidthPayor : Prop where
  port : Port W D r c
  issued : PayRules.Issued W c
  grant : PayRules.Grant W D r c

structure Payor : Prop extends WidthPayor W D r c where
  rankGrant : PayRules.RankGrant W D r c
  recall : PayRules.Recall W c
  pays : PayRules.Pays W c
  payout : PayRules.Payout W c

variable {W D r c}
variable {P : Pulp W} {g : Rise P.l Unit} {z : g.Tags} {d : Diadem g}
  {k : Crown d} {G : Face} {j : ℕ}

omit [W.Installed] [Payroll W] [Reamp] [Serre.Available] in
lemma Pulp.Brief.toll (E : P.Brief z G j k c) : P.toll G = P.vol := by
  simp [Pulp.toll, _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.slotScale, E.slots]

omit [Reamp] in
lemma WidthPayor.paysWidth (b : WidthPayor W D r c)
    (E : P.Brief z G j k c) {H : ℝ} (h : 1 ≤ H) {e m}
    (act : P.ActDeck G e m (fun _ => H)) (mode) :
    (P.widthWage z G j k mode h e m).Pays (tariff S.clock.totalDim) := by
  have eq : G.light (fun _ => S.clock.totalDim) = S.clock.totalDim := by
    simp [Face.light, E.slots]
  rw [← eq]
  exact (b.issued E h act).pays mode

omit [Reamp] in
lemma Pulp.localWage (mode : Seal.Mode) {H : ℝ} (h : 1 ≤ H) :
    (P.till z G j k mode).localWidth H = P.widthWage z G j k mode h
      {(P.terminal P.pol).card} (P.terminal P.pol).data :=
  dite_eq_left h

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
