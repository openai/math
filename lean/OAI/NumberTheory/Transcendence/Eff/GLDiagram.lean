module

public import OAI.NumberTheory.Transcendence.Eff.MatrixSADefs
public import OAI.NumberTheory.Transcendence.Eff.MatrixDefs
public import OAI.NumberTheory.Transcendence.Groups.GLDiagram

/-! # Semideciding properties of solutions to tensor constraints

Interface for the finite-certificate search. Constraints over an
effectively embedded ring in ℂ; vertices enumerable; predicates on
finite tuples semialgebraic.

We phrase this in terms of a potentially many-to-one `p : W → V`.
Think of elements of `W` as vertices equipped with some additional
display, aiding algorithmic operations; even the `ERep` on the
coordinate index type may depend on the display. Search will use
some chosen enumerable subfamily which still surjects onto all
vertices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective
open Groups Matrix

/-- Present the constraints by semidecision procedures. -/
def glDiagramData {W : Type*} [ERep W] {d : W → Type} [∀ w, DecidableEq (d w)]
    [∀ w, ERep (d w)] {K : Type*} [CommRing K] [ERep K]
    (D : GLDiagram d K) : ETask :=
  (INPUT w, finData (d w)) ∧ₑ
  (INPUT w, semi (D.fixed w)) ∧ₑ
  (INPUT v w f, semi (D.arr v w f)) ∧ₑ
  (INPUT v w u f, semi (D.pair v w u f))

/-- Semidecide universal properties by finite constraint certificates. -/
def GLDecision.{u,v,w} : Prop :=
  Can (ALL (K : Type u) [CommRing K] [ERep K] (σ : K →+* ℂ)
    (V : Type v) (d : V → Type) [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    (D : GLDiagram d K)
    (W : Type w) [ERep W] (p : W → V) [∀ i, ERep (d (p i))]
    (s : W → Prop) (_ : ∀ i, ∃ j, s j ∧ p j = i)
    (α : Type) [Finite α] [ERep α],
    enumerate K ⟶ₑ
    (INPUT k, esaC (σ k)) ⟶ₑ
    enumerate (Subtype s) ⟶ₑ
    glDiagramData (D.reindex p) ⟶ₑ
    finData α ⟶ₑ
    INPUT t : α → W,
    ALL P : (∀ i, GL (d (p (t i))) ℂ) → Prop,
      esa P ⟶ₑ semi (∀ g, D.Holds σ g → P (fun i ↦ g (p (t i)))))

end OAI.NumberTheory.Transcendence.Effective
