module

public import OAI.NumberTheory.Langlands.Obs
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.LiftAPI

/-!
# Lifting in an open positive region

For P4 §92, and P5. Here we state the lifting principle over a
`Sky`: in practice these are observations along a tester pencil
(possibly with several axes), valued in an abelian category.

* By default we ask for positivity on the nonnegative orthant.
  Strict positivity (`Bright`) means we have a bit of room to the left.
* Generators: a sequence of arrows into T depleting the rank deficit.
  `oneGrid`: to give an arrow T→Z it suffices to give compatible
  arrows out of the generators' domains, and test factorization
  pointwise.
* Lifting through a display: lift the domains and give
  enough relations at **one corner** and this induces a lift of T.

See `Sky.Path` for the statement, and `SkyAPI` (in separate file)
for when this works.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Flight

open Pair _root_.CategoryTheory
open scoped Ac

structure Sky (ι : Type) (D : TriCat.{0}) (E : Ac.{0}) where
  test : (ι → ℚ) → AF D.ac E

namespace Sky

variable {ι : Type} {C D : TriCat.{0}} {E : Ac.{0}}
    (s : Sky ι D E)

abbrev val x (Y) := (s.test x).sample Y
abbrev map x {Y Z : D} (f : Y ⟶ Z) := (s.test x).onTri f

def Lit (a : ι → ℚ) (Y : D) : Prop :=
  ∀ ⦃x⦄, a ≤ x → ∀ ⦃j⦄, j ≠ 0 → IsZeroA (obs (s.test x) Y j)

def Left (a : ι → ℚ) : Prop := ∀ i, a i < 0

def Bright (Y : D) : Prop := ∃ a, Left a ∧ s.Lit a Y

variable [Abel E] [Measured E]

/-- Positive generators. The step condition is given separately:
we will only use sequences with each arrow factoring through the next. -/
structure Generates (a) {B : ℕ → D} {T : D} (q : ∀ n, B n ⟶ T) : Prop where
  source n : s.Lit a (B n)
  target : s.Lit a T
  generates ⦃x⦄ : a ≤ x → Draft.Generates (s.test x) q

/-- Relation arrows landing in the kernel. At the corner their ranks
offset all but the specified liability b. One will budget liabilities
against the cost of the target. -/
def Relates (F : C ⥤ D) {V : C} {T : D} (g : F.obj V ⟶ T) (b : ℝ) : Prop :=
  ∀ ε, 0 < ε →
    ∃ U, ∃ r : U ⟶ V,
      s.Lit 0 (F.obj U) ∧ F.map r ≫ g = 0 ∧
      len E (s.val 0 (F.obj V)) ≤ (len E).rk (s.map 0 (F.map r)) + b + ε

/-- The working formalism under a display. Also use at identity. -/
structure Path (F : C ⥤ D) : Prop where
  exact : TriCat.Exact F
  cohom x : (s.test x).Cohom
  faithful {U V : C} : s.Bright (F.obj U) → s.Lit 0 (F.obj V) →
    ∀ f g : U ⟶ V, s.map 0 (F.map f) = s.map 0 (F.map g) → f = g
  faithfulTop {U V : D} : s.Bright U → s.Lit 0 V →
    ∀ f g : U ⟶ V, s.map 0 f = s.map 0 g → f = g
  factor {U V W : C} (f : U ⟶ W) (i : V ⟶ W) :
    s.Bright (F.obj U) → s.Lit 0 (F.obj V) → s.Lit 0 (F.obj W) →
    (∀ x, 0 ≤ x → (s.map x (F.map i)).Monic) →
    (s.map 0 (F.map f)).range ≤ (s.map 0 (F.map i)).range →
    ∃ g, g ≫ i = f
  oneGrid {B : ℕ → C} {T Z : C} (q : ∀ n, B n ⟶ T) (g : ∀ n, B n ⟶ Z) :
    s.Generates 0 (fun n => F.map (q n)) → s.Lit 0 (F.obj Z) →
    (∀ n, ∃ u, u ≫ q (n+1) = q n ∧ u ≫ g (n+1) = g n) →
    (∀ n x, 0 ≤ x → (s.map x (F.map (q n))).ker ≤ (s.map x (F.map (g n))).ker) →
    ∃! f, ∀ n, q n ≫ f = g n
  lift {B : ℕ → C} {T : D} (q : ∀ n, F.obj (B n) ⟶ T) {a} :
    Left a → s.Generates a q →
    (∀ n, ∃ u, F.map u ≫ q (n+1) = q n) →
    (∀ n, s.Relates F (q n) (len E (s.val 0 T))) →
    Draft.Emerges F q

end Sky
end OAI.NumberTheory.Langlands.LatticeModifications.Flight
