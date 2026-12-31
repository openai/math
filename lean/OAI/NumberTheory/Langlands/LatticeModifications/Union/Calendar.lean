module

public import OAI.NumberTheory.Langlands.LatticeModifications.Union.Foyer.Meaning
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.High
public import OAI.NumberTheory.Langlands.LatticeModifications.Pad.Frame
public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.Observance.Glimmer

/-!
# Timing wages on a broad marker

Paper 4.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Union
open ArithmeticIntersections Arith Supply Emission Solo KH Filter Moray Wall Filigree PIT
open Pad Bursary Inspector Observance LatticeModifications.Place Arith.Place
open scoped _root_.Topology Ac
attribute [local instance] Podium.minusQ
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
  [Serre.Available.{0}]
  {W : Palace S} {P : Pulp W} {I ι : Type}

namespace Foyer

/-- A Gallery show in each District. -/
abbrev Program {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit} (C : Census)
    (a : ι → District g) :=
  ∀ i, Theatre.Show (C.emblem l) (a i)

variable (s : Foyer P I) [Fintype ι] {g : Rise P.l Unit}

abbrev theatre (j : ℕ) : Theatre s.wa s.U P.y :=
  ⟨P.t, P.face, s.G, j, s.deck, s.m, s.H⟩

/-- Eligibility on the marker through years. -/
structure Booked (j : ℕ) (x : Qty) (A : I → Tokens) (n : I → Marker) : Prop where
  medal : (s.theatre j).Medal x A n
  live : XP.Live s.G (1 / 2) x 0

omit [Serre.Available] in
variable {s} in
lemma Booked.year {j x A n} (h : s.Booked j x A n) :
    OpenYear s.deck s.G 1 0 (glyph s.deck A) :=
  h.medal.year h.live (by norm_num) (by norm_num)

/-- Geometric vacancy assay. -/
abbrev glow (j : ℕ) {C : Census} {a : ι → District g} (y : ℚ) (A : I → Tokens)
    (u : Program C a) {d} (f : s.Fog d) : Prop :=
  Glows P.out s.deck P.t s.G j y (glyph s.deck A)
    (fun i => (u i).P) (fun i => (u i).gal) (Cloud.normalize d) f

variable (C : Census) (j : ℕ) (a : ι → District g) (y : ℚ)

/-- Credentials for use of this assay: for positive order, Glimmer
flashes on tickets across the years; Spark at fixed depth. -/
def Lit (A : I → Tokens) : Prop :=
  0 < y → ∀ u : Program C a,
    Flash P.out (C.emblem P.l) s.deck P.t s.G j y (glyph s.deck A)
      (fun i => (u i).P) (fun i => (u i).gal) ∧
    ∀ h, 0 < h → ∀ ε : ℝ, 0 < ε → ∃ n,
      ∀ᶠ i in s.U.f, ∀ B z, Filigree.Ticket (s.deck.epoch.inn i) s.G 1 0 (glyph s.deck A) B z →
        Observance.Spark a j y (fun l => (u l).P) (fun l => (u l).gal)
          (stayDose (o := P.out) s.deck P.t i B z) h n ε

/-- Horizontal spot earnings on the same zooms. Ticket params 1,0 as in Glow.
The lease yaw is y. -/
structure Hired (A : I → Tokens) (r : Sprig g) : Prop where
  wages : ∀ᶠ i in s.U.f, ∀ B z, Filigree.Ticket (s.deck.epoch.inn i) s.G 1 0 (glyph s.deck A) B z →
    Employed (stayDose (o := P.out) s.deck P.t i B z) (r.fleck _ j) y
  backs (k : s.Job) :
    (s.theatre j).Waxy y A r k ↔
      ∀ᶠ i in s.U.f, ∀ B z, Filigree.Ticket (s.deck.epoch.inn i) s.G 1 0 (glyph s.deck A) B z →
        let u := stayDose (o := P.out) s.deck P.t i B z
        (u.lease (r.fleck _ j)).Redeems u.U y (fun i => k i _)

/-- Joint meets the vacancy assay after specialization. -/
def Flares (A : I → Tokens) (k : ι → s.Job) : Prop :=
  ∀ u : Program C a, ∀ d, 0 < d →
    s.glow j y A u (s.mist d (Finset.univ.sup k))

/-- Unary saturation per piece, horizontal. -/
structure Mails (A : I → Tokens) (k : ι → s.Job) : Prop where
  zero : y = 0 → ∀ i, k i = ⊥
  earn : 0 < y → ∀ i, (s.theatre j).Sated (a i) y A (k i)

structure Paid (A : I → Tokens) (k : ι → s.Job) : Prop extends s.Mails j a y A k where
  piece : 0 < y → ∀ i, (s.theatre j).EchoEarned (a i) y A (k i)

end Foyer

/-- For assay activation. Part of Cover. -/
structure Registry (W : Palace S) (D : Daylight S) (r : Reservoir) (C : Census) : Prop where
  apply {P : Pulp W} {I ι : Type} [Fintype ι] {s : Foyer P I}
      {K j} {g : Rise P.l Unit} {bare : Pantry g} {M : ι → Pantry g} {v : ι → S.FanMap} {o} :
    let a i := (M i).district D (v i)
    s.Brace D r K j bare M v o →
    ∀ q x y, 0 < q → q < bare.rate D K → (∀ i, q < (M i).rate D K) →
    XP.Live s.G q x y →
      ∀ A T n, Frame s.station x A T n →
        s.Booked j x A n ∧
        s.Lit C j a y A ∧
        ∀ k, s.Paid j a y A k → s.Flares C j a y A k

end OAI.NumberTheory.Langlands.LatticeModifications.Union
