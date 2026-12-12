module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.Charts

/-! # Implicit closure and rank for collections of horizontal comparison charts -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Set Filter Topology KaehlerDifferential Cardinal IntermediateField
open OAI.NumberTheory.Transcendence.Fields

namespace Panel

variable (P : Panel)

/-- Indices of the comparison entries. -/
abbrev Entries := Σ i : P.I, (P.chart i).R × (P.chart i).R

/-- Variables: ordinary (`U`), base points, comparison entries. -/
abbrev Vars (U : Type) := U ⊕ P.Coords ⊕ P.Entries

/-- Point on graph of comparisons, with extra ordinary variables. -/
def graphPoint {U : Type} (u : U → ℂ) (x : P.Base) : P.Vars U → ℂ :=
  Sum.elim u <| Sum.elim (P.flat x) fun ⟨i,j,k⟩ => (P.chart i).comparison (x i) j k

def Solution (K : CF) {U : Type} (eqns : Finset (MvPolynomial (P.Vars U) K))
    (u : U → ℂ) (x : P.Base) : Prop :=
  x ∈ P.dom ∧ ∀ p ∈ eqns, MvPolynomial.aeval (P.graphPoint u x) p = 0

/-- Isolated solution for some finite polynomial equations over `K`, using these
ordinary variables, bases and branches. -/
def Isolated (K : CF) {U : Type} (u : U → ℂ) (x : P.Base) : Prop :=
  ∃ eqns, P.Solution K eqns u x ∧
    ∀ᶠ z in 𝓝 (u, x), P.Solution K eqns z.1 z.2 → z = (u, x)

end Panel

variable (S : Set Chart)

/-- All coordinates of isolated solutions with coefficients in `K`. -/
def rawImplicitSet (K : CF) : Set ℂ :=
  {a | ∃ (P : Panel), P.In S ∧ ∃ (U : Type) (_ : Finite U) (u : U → ℂ) (x : P.Base),
    P.Isolated K u x ∧ a ∈ range (P.graphPoint u x)}

/-- Implicit closure of a parameter field (with coefficients in its algebraic closure). -/
def implicitSet (K : CF) : Set ℂ := rawImplicitSet S K.acl

/-- Implicit closure on sets. -/
def implicitClosure (B : Set ℂ) : Set ℂ := implicitSet S (adjoin ℚ B)

/-- Field version; the carrier matches by theorem. -/
def implicitField (K : CF) : CF := (adjoin ℚ (implicitSet S K)).acl

instance (K : CF) : IsAlgClosed (implicitField S K) := by unfold implicitField; infer_instance

/-- Implicit rank over `K`, via dimension of differentials modulo parameters and
comparison forms. Identified with the implicit closure rank in `generators`. -/
def implicitRank (K : CF) (s : Set ℂ) : Cardinal :=
  Module.rank ℂ ((dSpan ℚ s).map (dSpan ℚ (K : Set ℂ) ⊔ chartDiscrepancySpan S ⊤).mkQ)

/-- The minimum formula (with subtraction expressed additively), indexed by all
panels of our collection and their points. -/
structure PanelMinimum (r : Cardinal)
    (td dim : (P : Panel) → P.Base → Cardinal) : Prop where
  lower : ∀ (P : Panel), P.In S → ∀ x ∈ P.dom,
    r + dim P x ≤ td P x ∧ td P x < ℵ₀
  attained : ∃ (P : Panel), P.In S ∧ ∃ x ∈ P.dom, r + dim P x = td P x

/-- Implicit closure and rank results. -/
structure ImplicitRank : Prop where
  /-- Differential characterization of implicit closure. -/
  closure (K) : implicitSet S K = {a | D ℚ ℂ a ∈ dSpan ℚ (K : Set ℂ) ⊔ chartDiscrepancySpan S ⊤}
  /-- Also the common kernel of derivations annihilating the parameters and
  satisfying all comparison differential equations. -/
  derivations (K : CF) (a : ℂ) : a ∈ implicitSet S K ↔
    ∀ δ : Derivation ℚ ℂ ℂ, (∀ b ∈ K, δ b = 0) →
      (∀ C ∈ S, ∀ x ∈ C.dom, C.discrepancyMap x δ.liftKaehlerDifferential = 0) →
      δ a = 0
  /-- Differential characterization even for isolation with this witness panel.
  In particular works for singular solutions. -/
  isolated (P : Panel) (h : P.In S) (K : CF) {U : Type} [Finite U] (u : U → ℂ)
      {x : P.Base} (hx : x ∈ P.dom) :
    P.Isolated K u x ↔
      dSpan ℚ (K : Set ℂ) ⊔ dSpan ℚ (range (P.graphPoint u x)) =
      dSpan ℚ (K : Set ℂ) ⊔ P.discrepancySpan x
  raw (K) : rawImplicitSet S K = implicitSet S K

  extensive (B) : B ⊆ implicitClosure S B
  monotone : Monotone (implicitClosure S)
  idempotent (B) : implicitClosure S (implicitClosure S B) = implicitClosure S B
  finitary {B a} : a ∈ implicitClosure S B →
    ∃ B' ⊆ B, B'.Finite ∧ a ∈ implicitClosure S B'
  exchange {B a b} : a ∈ implicitClosure S (insert b B) → a ∉ implicitClosure S B →
    b ∈ implicitClosure S (insert a B)

  /-- Rank for implicit closure: minimum size of a subset generating the set over `K`. -/
  generators (K : CF) (s : Set ℂ) : IsLeast
    {n | ∃ t ⊆ s, s ⊆ implicitSet S (K.adjoinSet t) ∧ Cardinal.mk t = n} (implicitRank S K s)
  /-- Rank = minimum of td_K(tuple, panel inputs, panel outputs) minus dimension of W
  modulo parameters. -/
  minimum (K : CF) {s : Set ℂ} (hs : s.Finite) :
    PanelMinimum S (implicitRank S K s)
      (fun P x => Algebra.trdeg K (adjoin K (s ∪ P.inputs x ∪ P.outputs x)))
      (fun P x => Module.rank ℂ ((P.discrepancySpan x).map (dSpan ℚ (K : Set ℂ)).mkQ))
  /-- The absolute rank formula uses the dimension of the discrepancy span. -/
  absolute {s : Set ℂ} (hs : s.Finite) :
    PanelMinimum S (implicitRank S qbar s)
      (fun P x => Algebra.trdeg ℚ (adjoin ℚ (s ∪ P.inputs x ∪ P.outputs x)))
      (fun P x => Module.rank ℂ (P.discrepancySpan x))

  /-- Absolute transcendence degree at an isolated solution over the
  algebraic numbers, given by the dimension of the discrepancy span. -/
  isolatedTD (P : Panel) (h : P.In S) {U : Type} [Finite U] (u : U → ℂ)
      (x : P.Base) (hi : P.Isolated qbar u x) :
    Algebra.trdeg ℚ (adjoin ℚ (range (P.graphPoint u x))) = Module.rank ℂ (P.discrepancySpan x)

  carrier (K) : (implicitField S K : Set ℂ) = implicitSet S K
  contains (K) : K ≤ implicitField S K
  closed {K} {C : Chart} (h : C ∈ S) {x} (hx : x ∈ C.dom)
      (hw : range x ⊆ implicitField S K) : C.outputs x ⊆ implicitField S K
  algClosed (K) : IsAlgClosed (implicitField S K)
  dSpan_absolute : dSpan ℚ (implicitField S qbar : Set ℂ) =
    chartDiscrepancySpan S (implicitField S qbar)
  dSpan (K) : dSpan ℚ (implicitField S K : Set ℂ) =
    dSpan ℚ (K : Set ℂ) ⊔ chartDiscrepancySpan S (implicitField S K)

def HorizontalImplicitRank : Prop := ∀ S, IsHorizontal S → ImplicitRank S

end OAI.NumberTheory.Transcendence.IteratedPeriods
