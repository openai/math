module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Defs

/-!
# Tree quotient API

Pointwise (one output test at a time) form.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tree

open CategoryTheory
open scoped Ac

/-- Universal property for adjoining the last edge. -/
def Glues {V : Ac.{0}} [Abel V] [Measured V]
    {M N : Type} {A B C D : V}
    (r : M → Mor A B) (s : N → Mor A C) (t : M × N → Mor A D) : Prop :=
  ∀ ⦃W : Ac.{0}⦄ [Abel W] [Measured W] [LengthComplete W]
    (F : AF V W), Passive F →
    ∀ ⦃Q : W⦄ (u : M × N → Mor (F A) Q),
      Factors (fun p => F.map (t p)) u ↔
        (∀ n, Factors (fun m => F.map (r m)) (fun m => u (m,n))) ∧
        (∀ m, Factors (fun n => F.map (s n)) (fun n => u (m,n)))

namespace Edge

variable {S T : Type} {w : S → ℝ} {v : T → ℝ}
  {V W : Ac.{0}} [Abel W] [Measured W]
  {X : Node w V} {Y : Node v W} {G : X.Act ⥤ Y.Act} {N : Type} {t : T}
  (e : Edge X Y G t N)

/-- Positive-cohomology tail and generation deficit estimate.
Deficit is tested against any map killing the generating family. -/
def Tail (l : ℝ) : Prop :=
  ∃ (C : ℝ) (s : Finset S), 0 < C ∧ (∀ q ∈ s, l < w q) ∧
    ∀ A {f}, 0 ≤ f →
      (∀ q ∈ s, X.Q.J 1 ((X.Γ q).obj A) ≤ f) →
      Y.Q.J 1 ((Y.Γ t).obj (G.obj A)) ≤ C * f ∧
      ∀ ⦃Q : W⦄ (h : Mor (Y.val t (G.obj A)) Q),
        (∀ n, e.beta A n ≫ₐ h = 0) → (len W).rk h ≤ C * f

section

variable [Abel V] [Measured V]
  {M : Type} {A E : X.Act} {B : Y.Act}

/-- Conclusions for adding edge arrows g, masks N, to an active row r. -/
structure Step (r : M → (A ⟶ E)) (g : N → (B ⟶ G.obj A))
    (i : IsoA (Y.val t B) (e.F (X.val e.s A))) : Prop where
  good : Y.Good (Tree.attach G g r) t
  glues : Glues (fun m => i.hom ≫ₐ e.F.map (X.row r e.s m)) (Y.row g t)
    (Y.row (Tree.attach G g r) t)
  presents {s} : Stencil.Presents s (X.row r e.s) →
    (e.attach i s).Presents (Y.row (Tree.attach G g r) t)

end

/-- Main conclusions for an edge with input threshold l. -/
structure Sound [Abel V] [Measured V] (l : ℝ) : Prop where
  degree {A} : (∀ s, l < w s → X.Pure s A) → Y.Pure t (G.obj A)
  tail : e.Tail l
  step {M : Type} {A E : X.Act} {B : Y.Act}
      {r : M → (A ⟶ E)} {g : N → (B ⟶ G.obj A)}
      {i : IsoA (Y.val t B) (e.F (X.val e.s A))} :
    X.Regular r l → e.Lift i g → e.Step r g i

end Edge

structure API : Prop where
  start {S : Type} {w : S → ℝ} {V : Ac.{0}} [Abel V] [Measured V]
    {X : Node w V} {A : X.Act} {s : S} :
    X.Pure s A →
    X.Good (Tree.start A) s ∧
    Stencil.empty.Presents (X.row (Tree.start A) s)
  edge {S T : Type} {w : S → ℝ} {v : T → ℝ}
    {V W : Ac.{0}} [Abel V] [Measured V] [LengthComplete V]
    [Abel W] [Measured W] [LengthComplete W]
    {X : Node w V} {Y : Node v W} {G : X.Act ⥤ Y.Act} {N : Type} {t : T}
    {e : Edge X Y G t N} {Seed : ℝ → X.Act → Prop} {c l : ℝ} {d : ℕ} :
    X.Basis Seed d → e.Law Seed c → l < c → e.Sound l

end OAI.NumberTheory.Langlands.LatticeModifications.Tree
