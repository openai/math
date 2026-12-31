module

public import OAI.NumberTheory.Langlands.LatticeModifications.Union.Calendar
public import OAI.NumberTheory.Langlands.LatticeModifications.Union.Foyer.Pin

/-!
# Clockwork: trace assay on a broad marker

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

variable (s : Foyer P I) [Fintype ι] {g : Rise P.l Unit}
  (D : Daylight S) (r : Reservoir) (C : Census) (j : ℕ) (a : ι → District g)

/-- Horizontal and vacancy credentials. -/
structure Story (y : ℚ) (x : Qty) (A : I → Tokens) (n : I → Marker) : Prop where
  fixture : ∃ K, ∃ bare : Pantry g, ∃ M : ι → Pantry g, ∃ v o q T,
    s.Brace D r K j bare M v o ∧
      0 < q ∧ q < bare.rate D K ∧ (∀ i, q < (M i).rate D K) ∧
      XP.Live s.G q x y ∧ Frame s.station x A T n ∧
      a = fun i => (M i).district D (v i)
  booked : s.Booked j x A n
  slot : Pinned g P.t j
  agrees (p q : Plate s.lamps) :
    s.Matches A n p q ↔
      EvenBle s.station s.lamps n (fun i => p i (A i)) (fun i => q i (A i))
  lit : s.Lit C j a y A
  hired : 0 < y → ∀ i r, Well (o := P.out) (a i) r → s.Hired j y A r
  unison : ∃ u : Program C a, ∀ i, (u i).gal.step = Digit.logP P.p
  showplay : Nonempty (Program C a)
  saturate : ∃ k, s.Mails j a y A k
  promoted {k} : s.Mails j a y A k → s.Paid j a y A k
  flares {k} : s.Mails j a y A k → s.Flares C j a y A k

/-- Warranty at this pose, including the slit criterion. -/
structure Cover (y : ℚ) (x : Qty) (A : I → Tokens) (n : I → Marker)
    (Q : Plate s.lamps) : Prop extends s.Story D r C j a y x A n where
  through {k} : s.Mails j a y A k →
    ∀ u : Program C a, ∀ d (p : 0 < d) (le : d ≤ s.H),
      s.Sees A n p le (s.glow j y A u)
        (Finset.univ.sup k) (Q.push (s.δ (s.H - d)))

variable {s D r C j a} in
/-- Honesty criterion on this appointment. -/
lemma Cover.honest_iff {y x A n Q} (w : s.Cover D r C j a y x A n Q)
    (u : Program C a) {d} (p : 0 < d) (le : d ≤ s.H) (R : Plate s.lamps) :
    s.Honest A n p le (s.glow j y A u) R ↔
      EvenBle s.station s.lamps n
        (fun i => (Q.push (s.δ (s.H - d))) i (A i)) (fun i => R i (A i)) := by
  obtain ⟨_, h⟩ := w.saturate
  exact (w.through h u d p le).honest_iff.trans (w.agrees _ _)

/-- This warranty works against Renewal. Take any renewal Q (at the
**full** width) — thus a plate targeting broad appointments. Now on each
such marker (with Frame), want a Cover. Thus e.g. the slit criterion
for every fixed aperture. -/
def Warranty (o : ι → Ribbon P.out S) : Prop :=
  ∀ y : ℚ, 0 ≤ y → ∀ᶠ x in XP.highSum s.G,
    ∀ Q, Renewal s.station x (s.badge (Finset.univ.sup o) y) Q →
      ∀ A T n, Frame s.station x A T n → s.Cover D r C j a y x A n Q

abbrev schedule (e : I → ℝ) := (s.wa.plate.film.years e).lamp s.m

abbrev signboard (e : I → ℝ) (o : Ribbon P.out S) (y : ℚ) : Plate (s.schedule e) :=
  XP.brow (s.wa.narrow e (fun _ => o)) s.m y

abbrev bill (A : I → Tokens) (d : ℝ) (i : I) :=
  (P.act.armor.eye (Cloud.normalize d)).eval.map (s.wa.plate.actor.bill (s.m i) (A i))

/-- Voucher agrees with billing preimage through an aperture schedule. -/
def QuotesAt (A : I → Tokens) (n : I → Marker)
    (e : I → ℝ) (k : s.Job) (Q : Plate (s.schedule e)) : Prop :=
  Tendsto (fun i =>
    rdist ((s.bill A (e i) i).pull (Q i (A i))) (s.wa.tag (s.m i) (e i) (A i) (k i _)) /
        s.station.unit n i) s.U.f (𝓝 0)

end Foyer

structure Clockwork (W : Palace S) (D : Daylight S) (r : Reservoir) (C : Census) : Prop where
  grant {P : Pulp W} {I ι : Type} [Fintype ι] {s : Foyer P I}
      {K j} {g : Rise P.l Unit} {bare : Pantry g} {M : ι → Pantry g} {v o} :
    s.Brace D r K j bare M v o →
    s.Warranty D r C j (fun i => (M i).district D (v i)) o
  tick {P : Pulp W} {I ι : Type} [Fintype ι] {s : Foyer P I}
      {K j} {g : Rise P.l Unit} {bare : Pantry g} {M : ι → Pantry g} {v : ι → S.FanMap}
      {o q x y A T n} :
    let a i := (M i).district D (v i)
    s.Brace D r K j bare M v o →
    0 < q → q < bare.rate D K → (∀ i, q < (M i).rate D K) →
    XP.Live s.G q x y → Frame s.station x A T n →
    s.Story D r C j a y x A n ∧
      ∀ Q, Renewal s.station x (s.badge (Finset.univ.sup o) y) Q → s.Cover D r C j a y x A n Q
  play {P : Pulp W} {I ι : Type} [Fintype ι] {s : Foyer P I}
      {K j} {g : Rise P.l Unit} {bare : Pantry g} {M : ι → Pantry g} {v : ι → S.FanMap}
      {o q x y A T n} :
    let a i := (M i).district D (v i)
    s.Brace D r K j bare M v o →
    0 < q → q < bare.rate D K → (∀ i, q < (M i).rate D K) →
    XP.Live s.G q x y → Frame s.station x A T n →
    ∀ k, s.Mails j a y A k →
      ∀ (e : I → ℝ) Q, (∀ᶠ i in s.U.f, 1 ≤ e i) →
        Renewal s.station x (s.signboard e (Finset.univ.sup o) y) Q →
          s.QuotesAt A n e (Finset.univ.sup k) Q

end OAI.NumberTheory.Langlands.LatticeModifications.Union
