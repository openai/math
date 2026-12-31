module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Crate
public import OAI.NumberTheory.Langlands.DG.Cpx
public import OAI.NumberTheory.Langlands.Price.Scripts

/-!
# Generation outputs: presentation, boxes and degree
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory Supply PIT Filter
open scoped Ac

open DG

/-- All cells satisfy a given predicate (up to isomorphism of complexes
in the homotopy category). -/
def Built {C : Type} [Category.{0} C] [Preadditive C] [Linear ℚ C]
    (p : C → Prop) (X : (cpx C).Obj) : Prop :=
  ∃ (Y : (cpx C).Obj), Nonempty (X ≅ Y) ∧ ∀ i, p (Y.cell i)

variable {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M}
  {A : Face} {D : DGCat.{0}} [Stable D]

abbrev HighCells {U : UFrame I} {r : Region M} {p : Grain M.N → Prop}
    (w : Col → ℚ) :
    (cpx (Yard U v r p)).Obj → Prop :=
  Built (fun a => w ≤ a.grain.width)

def Gapped (B : Crate A) {U : UFrame I} {r : Region M} {p : Grain M.N → Prop}
    (X : Diag seq (cpx (Yard U v r p))) : Prop :=
  ∃ w, B.Core w ∧ ∀ n, HighCells w (X.ob n)

/-- The stronger presentation claim for a box (scripts with a uniform gap). -/
def Crate.scripts (B : Crate A) (P : Price D.triCat)
    (j : Enh (cpx (B.cells H v)) D) (X : Diag seq (cpx (B.cells H v))) : Prop :=
  Gapped B X ∧ P.Pres j X

def Crate.restrict (B : Crate A) (sub : A ⊆ H.st.F)
    (j : Enh (cpx (Raw H v)) D) : Enh (cpx (B.cells H v)) D :=
  j.comp (cpx.map (B.pour _ _ sub)).enh

/-- All cells have *cohomological* degree ≤ q. -/
def Degrees {C : Type} [Category.{0} C] [Preadditive C] [Linear ℚ C]
    (q : ℤ) (X : (cpx C).Obj) : Prop :=
  ∀ i, - X.shift i ≤ q

/-- Degree-controlled lift of the object by a uniformly gapped script,
with literal cell bounds. -/
def Crate.Supplies (B : Crate A) (P : Price D.triCat)
    (j : Enh (cpx (B.cells H v)) D) (q : ℤ) (X : D.Obj) : Prop :=
  ∃ (S : Diag seq (cpx (B.cells H v))), ∃ w,
    B.Core w ∧ (∀ n, Degrees q (S.ob n) ∧ ∀ i, w ≤ ((S.ob n).cell i).grain.width) ∧
    ∃ f : j.comp S ⟶ seq.const X, P.SRC f

/-- Full presentation goal. -/
abbrev Whole (P : Price D.triCat) (j : Enh (cpx (Raw H v)) D) :=
  seq.Presents (P.Pres j) j

/-- Face presentation and degree generation goal, with given angle payment.

For the intended application, `θ t` is the dimension-weighted sum of
arguments (divided by π) at the deciding parameter shifted by t. -/
structure FaceGoal (sub : A ⊆ H.st.F) (P : Price D.triCat)
    (j : Enh (cpx (Raw H v)) D) (θ : (Col → ℚ) → ℝ) : Prop where
  box (B : Crate A) :
    seq.Presents (B.scripts P (B.restrict sub j)) (B.restrict sub j)
  supplies (B : Crate A) (p : ℝ) (X : D.Obj) (q : ℤ)
    (t : Col → ℚ) : P.High p X → B.Core (-t) → -(q : ℝ)-1 < p - θ t →
    B.Supplies P (B.restrict sub j) q X

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
