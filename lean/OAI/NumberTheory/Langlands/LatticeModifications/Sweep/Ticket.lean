module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Core
public import OAI.NumberTheory.Langlands.Price.Integral
public import OAI.NumberTheory.Langlands.Price.CompareDefs
public import OAI.ArithmeticGeometry.Langlands.Slot.Bpf.SlotBpf

/-!
# Paying for sweeps: input interface

An incoming residual has a debit (there is a proof of affordability of
the operations it is made out of). The essential gate estimate is the
`Transmits` property, for **narrow** objects, starting with an error
measurement typically involving just a cokernel rank. This is also used
for preparations.

This file states what properties suffice to get the sweeps. Uniformity
bookkeeping:

* fixing a grid, d, and cost tables, each step has constants
  K (uniform in the aperture), D (not uniform);
* knowing K we pay C (not depending on D) in the low-tail estimate;
* we can require a very accurate gate going into each regular step,
  knowing all costs (including non-uniform ones) of preceding steps.
  Apertures can thus be chosen **before** choosing a particular occupant.

See also joint propagation theorem (for getting `Transmits`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open CategoryTheory UpperHalfPlane ArithmeticGeometry.Langlands.Slot

/-- Cokernel rank (missed rank) at a floor. -/
def miss {W : TriCat.{0}} (Q : Price W) (f : ℝ) {A B : W} (a : A ⟶ B) : ℝ :=
  Q.r f B - Q.rk f a

/-- Uniform cost tables for all slots used in a part of a sweep. -/
structure Book where
  rates : Rates
  bpfCost : ℝ → ℝ

/-- A budgeted width slot, including the BPF bound. -/
structure Book.Allows (b : Book) (d : ℕ) (X : RatSlot) : Prop where
  budget : X.Budget d b.rates
  bpf : X.Bpf b.bpfCost

/-- A budgeted slot with discrete-phase coefficients. -/
structure Book.Seat (b : Book) (G : Grid) (X : RatSlot) : Prop extends b.Allows G.d X where
  whole : X.Q.IsIntegral

/-- Nominal dispersion budget for a step's output. We spend only
differences (and hence have a summable schedule). -/
def sway (n : ℕ) : ℝ := 1/16 + 1 / (256 * (n + 1 : ℝ))

def activeFloor (p f : ℝ) : Prop :=
  p - 21 / 25 ≤ f ∧ f ≤ p - 4 / 25

variable {X Y : RatSlot}

/-- Narrow at base price and a particular budget, center p arbitrary. -/
def Slim (X : RatSlot) (n : ℕ) (p : ℝ) (A : X.Act) : Prop :=
  (X.P I).Icc (p - sway n) (p + sway n) A

/-- A class of tests on future residuals, parametrized by a required
accuracy η (we only use nonnegative η). In a typical application
these are cone masses of eligible small gates. The debit is on
**all** eligible tests, so affordability depends only on the slot
and the class, not the future itinerary. -/
def Tests (X : RatSlot) : Type :=
  ℝ → (X.Act → ℝ) → Prop

/-- Debit certificate. -/
inductive Debit (q : Tests X) (n : ℕ) : ℝ → ℝ → X.Act → Prop
| narrow {e h A p} (thin : Slim X n p A)
    (mass : (X.P I).mass A ≤ h)
    (all : ∀ η g, 0 ≤ η → q η g → g A ≤ e + η * h) :
    Debit q n e h A
| cone {A B C e h f k} : X.Act.ext A B C →
    Debit q n e h A → Debit q n f k B → Debit q n (e+f) (h+k) C
| mono {e h A} : Debit q n e h A → ∀ {f k}, e ≤ f → h ≤ k → Debit q n f k A
| iso {e h A B} : Debit q n e h A → (A ≅ B) → Debit q n e h B

/-- The port charged by `Debit`. -/
def Tests.port (q : Tests X) : Port X where
  covers := Debit q
  iso := Debit.iso
  mono := Debit.mono

/-- A transfer step exact with small phase fees and uniform mass fee. -/
structure Glides (G : Grid) (n : ℕ) (S : X.Act ⥤ Y.Act) (K : ℝ) : Prop where
  exact : TriCat.Exact S
  base : (X.P I).Sends (Y.P I) S (sway n - sway (n+1))
  gap : (X.P (G.gap (n+1))).Sends (Y.P (G.gap (n+1))) S (1 / 16)
  mass (A) : (Y.P I).mass (S.obj A) ≤ K * (X.P I).mass A

/-- Propagation estimate on narrows:
cokernel error gives small cone masses of future gates.
The next accuracy `τ` multiplies the costly mass term. -/
def Transmits (n : ℕ) (S : X.Act ⥤ Y.Act)
    (err : ℝ → X.Act → ℝ) (q : Tests Y) (K D : ℝ) : Prop :=
  ∀ {A p}, Slim X (n+1) p A →
  ∀ {f}, activeFloor p f →
  0 ≤ err f A ∧
  ∀ τ g, 0 ≤ τ → q τ g →
    g (S.obj A) ≤ K * err f A + τ * (D * (X.P I).mass A)

/-- Seed predicate: evaluated past some base point, the seed-action
retains phase bounds exactly (closed bounds suffice). -/
def Seeded (L : X.Coef ⥤ Y.Act) (y : ℚ) : Prop :=
  TriCat.Exact L ∧ ∀ u, y ≤ u → X.Q.Sends Y.Q (L ⋙ Y.Γ u) 0

/-- The tariff on a future-clean seed-action. -/
def Bare (L : X.Coef ⥤ Y.Act) (q : Tests Y) (D : ℝ) : Prop :=
  (∀ Z, (Y.P I).mass (L.obj Z) ≤ D * X.Q.mass Z) ∧
  ∀ τ g, 0 ≤ τ → q τ g → ∀ Z, g (L.obj Z) ≤ τ * (D * X.Q.mass Z)

/-- Nonnegative test that can be used through cones. -/
structure TestLaw (g : X.Act → ℝ) : Prop where
  nonneg (A) : 0 ≤ g A
  iso {A B} : (A ≅ B) → g A = g B
  cone {A B C} : X.Act.ext A B C → g C ≤ g A + g B

/-- A test vouches for the two evaluations at this operation. The
first typically applies at T: err measured there is missed rank of
the whole arrow; it is bounded by the cone mass of the actual gate.
The second applies to S-β after evaluation at `y`, where the
**same** missed rank occurs, after also evaluating at the label. -/
def Vouches {t : ℚ}
    (err : ℝ → X.Act → ℝ) (g : X.Act → ℝ)
    {S : X.Act ⥤ Y.Act} {L : X.Coef ⥤ Y.Act}
    (β : (X.Γ t ⋙ L) ⟶ S) (y : ℚ) (K : ℝ) : Prop :=
  TestLaw g ∧
  (∀ f A, err f A ≤ g A) ∧
  (∀ f A, miss Y.Q f ((Y.Γ y).map (β.app A)) ≤ K * g A)

/-- Consequence available for a step after choosing the uniform fare C.
All the ground-level inputs have to be shown for the concrete operations. -/
def StepFare (G : Grid) (b : Book) (n : ℕ) (K C : ℝ) : Prop :=
  ∀ {X Y : RatSlot} {q : Tests Y} {S : X.Act ⥤ Y.Act} {err D},
    b.Seat G X → b.Seat G Y → Glides G n S K →
    K ≤ D → Transmits n S err q K D →
    Launch G n q.port C D S err ∧
    ∀ {L : X.Coef ⥤ Y.Act} {p : Tests X} {y : ℚ} {η g}
      (β : (X.Γ (G.label n) ⋙ L) ⟶ S),
      G.label n ≤ y → y ≤ G.label n + 1 → Seeded L y → Bare L q D →
      0 ≤ η → p η g → Vouches err g β y K →
      Advance G n p.port q.port C D η β

/-- API: knowing the uniform kinematic and error constants the
one-step theorem determines a fare. It does not depend on menu size,
`D`, aperture, or station. -/
class StepAPI : Prop where
  fee (G : Grid) (b : Book) (n : ℕ) {K : ℝ} : 1 ≤ K →
    ∃ C : ℝ, 1 ≤ C ∧ StepFare G b n K C

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
