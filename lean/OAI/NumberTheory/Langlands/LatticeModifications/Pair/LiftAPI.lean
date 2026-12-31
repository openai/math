module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Raster
public import OAI.NumberTheory.Langlands.BiproDefs
public import OAI.NumberTheory.Langlands.Price.CompareDefs
public import OAI.NumberTheory.Langlands.Price.HalfComplete

/-!
# Positive lifting, abstract part

Paper 4 §92. One criterion for existence, one
for arrows.

* `Generates`: a sequence of arrows into T exhausting on a test.
* `Reaches`: propagation along tests; from a corner one reaches all.
* `Emerges`: given a display, a generating sequence of arrows
  q(n):F(B(n))→T, the goal that T lifts through the display with the
  arrows.
* `Template`: relation arrows with enough rank at one test.
* `OneGrid`: arrows out by compatible values on generators.
* `LiftAPI`: one-grid and emergence principles.

A typical use on one pencil with a screen occupying points
`[0,n]` of a mesh. B(n),T positive on these and a few preceding
points, q(n) exhausts on all these. Corner = point 0; thanks
to final two Koszul maps, reach other points successively.
Relations need not use the negative points.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac
open _root_.CategoryTheory Filter Topology

namespace Draft

variable {C D : TriCat.{0}} {E : Ac.{0}} [Abel E] [Measured E]

/-- Exhaustion condition. -/
def Generates (t : AF D.ac E) {S : ℕ → D} {T : D} (q : ∀ n, S n ⟶ T) : Prop :=
  Tendsto (fun n => len E (t (D.pack T)) - (len E).rk (t.map (D.packMor (q n)))) atTop (𝓝 0)

variable {S : ℕ → D} {T : D}


/-- Propagation witness; also implies exhaustion at the reached view. -/
inductive Reaches (q : ∀ n, S n ⟶ T) (p : AF D.ac E) : AF D.ac E → Prop where
  | corner (h : Generates p q) : Reaches q p p
  | iso {x y} (h : Reaches q p x) (e : AI x y) : Reaches q p y
  | sum {I : Type} [Finite I] {x : I → AF D.ac E} (h : ∀ i, Reaches q p (x i)) :
      Reaches q p (sumAF x)
  | lace {x y z} (a : AT x y) (b : AT y z)
      (gen : Generates x q) (h : Reaches q p y)
      (end₁ : ExactA (a.app (D.pack T)) (b.app _))
      (end₂ : (b.app (D.pack T)).Epic)
      (nil : ∀ n, a.app (D.pack (S n)) ≫ₐ b.app _ = 0)
      (epi : ∀ n, (b.app (D.pack (S n))).Epic) : Reaches q p z

/-- Lift with arrows. -/
def Emerges (F : C ⥤ D) {B : ℕ → C} (q : ∀ n, F.obj (B n) ⟶ T) : Prop :=
  ∃ (X : C) (i : F.obj X ≅ T) (s : ∀ n, B n ⟶ X), ∀ n, F.map (s n) ≫ i.hom = q n

variable {s : Format}


/-- Numeric template at the corner: a single relation arrow.
For each `n` the choices are independent. -/
def Row (F : C ⥤ D) (R : Screen s D E) (p : AF D.ac E)
    {U : C} (g : F.obj U ⟶ T) (η : ℝ) : Prop :=
  ∃ (A : C) (r : A ⟶ U),
    R.grid.Pos (D.pack (F.obj A)) ∧ F.map r ≫ g = 0 ∧
    len E (p (D.pack (F.obj U))) ≤ len E (p (D.pack T)) +
      (len E).rk (p.map (D.packMor (F.map r))) + η

/-- Full existence criterion. -/
structure Template (F : C ⥤ D) (R : Screen s D E) (p : AF D.ac E)
    {B : ℕ → C} (q : ∀ n, F.obj (B n) ⟶ T) : Prop where
  target : R.grid.Pos (D.pack T)
  source n : R.grid.Pos (D.pack (F.obj (B n)))
  step (n : ℕ) : ∃ u, F.map u ≫ q (n+1) = q n
  reaches (i) : Reaches q p (R.view i)
  relation n η : 0 < η → Row F R p (q n) η

/-- One-grid exhaustion. Coherence does not ask that the step
arrows be monic. -/
structure Feeds (R : Screen s D E) (q : ∀ n, S n ⟶ T) : Prop where
  target : R.grid.Pos (D.pack T)
  source n : R.grid.Pos (D.pack (S n))
  step n : ∃ u, u ≫ q (n+1) = q n
  generates i : Generates (R.view i) q


/-- One-grid principle. -/
def OneGrid (R : Screen s D E) : Prop :=
  ∀ {S : ℕ → D} {T} {q : ∀ n, S n ⟶ T}, Feeds R q →
    ∀ {Z}, R.grid.Pos (D.pack Z) → ∀ g : ∀ n, S n ⟶ Z,
      (∀ n, ∃ u, u ≫ q (n+1) = q n ∧ u ≫ g (n+1) = g n) →
      (∀ n i, ((R.view i).map (D.packMor (q n))).ker ≤
        ((R.view i).map (D.packMor (g n))).ker) →
      ∃! f, ∀ n, q n ≫ f = g n

end Draft

open Draft

class LiftAPI : Prop where
  oneGrid {D : TriCat.{0}} {E : Ac.{0}} [Abel E] [Measured E]
    {s : Format} {Q : Price D} {R : Screen s D E} :
    Q.DirectComplete → R.Projects Q → OneGrid R

  emerges {C D : TriCat.{0}} {E : Ac.{0}} [Abel E] [Measured E]
    {s : Format} {P : Price C} {Q : Price D} {R : Screen s D E} {F : C ⥤ D}
    (hc : P.DirectComplete) (hd : Q.DirectComplete)
    (disp : P.Display Q F)
    (proj : R.Projects Q)
    {p} {B : ℕ → C} {T} {q : ∀ n, F.obj (B n) ⟶ T}
    (tpl : Template F R p q) : Emerges F q

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
