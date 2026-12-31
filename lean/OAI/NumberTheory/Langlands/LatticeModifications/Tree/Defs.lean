module

public import OAI.ArithmeticGeometry.Langlands.Slot
public import OAI.NumberTheory.Langlands.Price.IntegralRead
public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Stencil

/-!
# Tree quotient data

One-edge assumptions from P4 `trees:inputs` and tree row formalism.
We package the assumptions in the form useful for the proof: on the
one-edge operation **as seen after both evaluations** (so a single
interface handles both staying at the old vertex and moving to the
new one). In particular we only need price comparison for T, as
in the manuscript.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tree

open ArithmeticGeometry.Langlands

open CategoryTheory CategoryTheory.Limits UpperHalfPlane
open scoped Ac

/-- A slot equipped with degree-zero realization. -/
structure Node {S : Type} (w : S → ℝ) (V : Ac.{0}) extends Slot w where
  H : AF Coef.ac V

variable {S T : Type} {w : S → ℝ} {v : T → ℝ} {V W : Ac.{0}}
  (X : Node w V) (Y : Node v W)

namespace Node

/-- Degree-zero evaluation. -/
def val (s : S) (A : X.Act) : V := X.H (X.Coef.pack ((X.Γ s).obj A))

def map (s : S) {A B : X.Act} (f : A ⟶ B) : Mor (X.val s A) (X.val s B) :=
  X.H.map (X.Coef.packMor ((X.Γ s).map f))

/-- Concentrated in degree zero. -/
def Pure (s : S) (A : X.Act) : Prop := X.Q.Icc 0 0 ((X.Γ s).obj A)

variable {M : Type} {A E : X.Act}

/-- Evaluate an active row in degree zero. -/
def row (r : M → (A ⟶ E)) (s : S) (m : M) := X.map s (r m)

/-- Purity and generation on a row. -/
structure Good (r : M → (A ⟶ E)) (s : S) : Prop where
  source : X.Pure s A
  target : X.Pure s E
  generates : Generates (X.row r s)

def Regular (r : M → (A ⟶ E)) (l : ℝ) : Prop := ∀ s, l < w s → X.Good r s

variable (Seed : ℝ → X.Act → Prop)

/-- Nonpositive complexes of seeds positive at c. -/
inductive Raw (c : ℝ) : X.Act → Prop
  | seed {a A} : 0 < a + c → Seed a A → Raw c A
  | zero {A : X.Act} : IsZero A → Raw c A
  | ext {A B D} : X.Act.ext A B D → Raw c A → Raw c D → Raw c B
  | susp {A B} : X.Act.susp A B → Raw c A → Raw c B

variable [Abel V] [Measured V]

/-- Background probe and one-slot generation hypotheses. -/
structure Basis (d : ℕ) : Prop where
  boxes : ∃ b, X.Boxes d b
  zeroth : X.Q.Zeroth X.H
  positive {a A} (s) : Seed a A → 0 < a + w s → X.Pure s A
  generate {c x z E} : -z.re < x → x < c → d * Slot.angle z x < 1/2 →
    (X.P z).High (-1/3) E →
    ∀ ε : ℝ, 0 < ε → ∃ P Q, X.Act.ext P E Q ∧
      X.Raw Seed c P ∧ (X.P z).mass ((X.P z).lower 1 Q) ≤ ε

end Node

variable (G : X.Act ⥤ Y.Act)

/-- Wire data for one test on one new edge, with masks indexed by N. -/
structure Edge (t : T) (N : Type) where
  /-- Test on previous active slot. -/
  s : S
  /-- Extend by the new passive wire(s). -/
  F : AF V W
  /-- Evaluated edge rows on arbitrary inputs. -/
  beta : ∀ A, N → Mor (F (X.val s A)) (Y.val t (G.obj A))

variable {X Y G} {N : Type} {t : T}

namespace Edge

variable (e : Edge X Y G t N)

/-- Price requirements on the evaluation after the operation.
For lower bound it suffices to have loss 1/3 at arbitrarily shallow
prices with any given center < c; for upper bound one price suffices.
-/
structure Prices (X : Node w V) (Y : Node v W) (G : X.Act ⥤ Y.Act) (t : T) (c : ℝ) :
    Prop where
  lower {x η} : x < c → 0 < η →
    ∃ (z : ℍ) (D : ℝ), -z.re = x ∧ z.im < η ∧ 0 < D ∧
      (∀ p A, (X.P z).Ge p A → Y.Q.Ge (p - 1/3) ((Y.Γ t).obj (G.obj A))) ∧
      ∀ A, Y.Q.mass ((Y.Γ t).obj (G.obj A)) ≤ D * (X.P z).mass A
  upper : ∃ z, ∀ p A, (X.P z).Low p A →
    Y.Q.Low (p + 1/3) ((Y.Γ t).obj (G.obj A))

/-- The evaluated one-edge hypotheses, with input cutpoint c
(lower than or equal to the actual test width). -/
structure Law [Abel V] [Measured V] [Abel W] [Measured W]
    (Seed : ℝ → X.Act → Prop) (c : ℝ) : Prop where
  room : c ≤ w e.s
  exact : TriCat.Exact (G ⋙ Y.Γ t)
  prices : Prices X Y G t c
  zeroth : Y.Q.Zeroth Y.H
  passive : Passive e.F
  natural {A B : X.Act} (f : A ⟶ B) (n : N) :
    e.F.map (X.map e.s f) ≫ₐ e.beta B n = e.beta A n ≫ₐ Y.map t (G.map f)
  positive {a A} : Seed a A → 0 < a + c →
    Y.Pure t (G.obj A) ∧ Generates (e.beta A)

variable {M : Type} {A E : X.Act} {B : Y.Act}

/-- Agreement between the active edge arrows and the wire description. -/
structure Lift (i : IsoA (Y.val t B) (e.F (X.val e.s A))) (g : N → (B ⟶ G.obj A)) :
    Prop where
  source : Y.Pure t B
  comm (n : N) : Y.map t (g n) = i.hom ≫ₐ e.beta A n

/-- Extend the constraints to the new edge. -/
def attach (i : IsoA (Y.val t B) (e.F (X.val e.s A)))
    (s : Stencil (X.val e.s A) M) : Stencil (Y.val t B) (M × N) :=
  ((s.map e.F).attach (e.beta A)).pre i.hom

end Edge

/-- Start the tree row at a single vertex. -/
def start {C : TriCat.{0}} (A : C) (_ : Unit) : A ⟶ A := 𝟙 A

/-- Add an edge to the tree row, using G (stay or move) as operation. -/
def attach {C D : TriCat.{0}} (G : C ⥤ D) {M : Type} {A E : C} {B : D}
    (g : N → (B ⟶ G.obj A)) (r : M → (A ⟶ E)) (p : M × N) : B ⟶ G.obj E :=
  g p.2 ≫ G.map (r p.1)

end OAI.NumberTheory.Langlands.LatticeModifications.Tree
