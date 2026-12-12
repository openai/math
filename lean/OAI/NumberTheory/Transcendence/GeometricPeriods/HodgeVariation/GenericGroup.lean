module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.Closed
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Topology.Baire.Lemmas
public import OAI.NumberTheory.Transcendence.GeometricPeriods.HodgeVariation.Equations

/-!
# Generic Mumford–Tate in a variation

Work after Betti marking. Only need that W is locally constant and
F a holomorphic filtration (no regular singularities, horizontality,
or even compatibility with deck transformations required).

Analogous to `IteratedPeriods.JointDifferentials` on various geometric systems
and to `PeriodSystems.MarkedHodgeLoci`. Definitions adapted from there.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.GeometricPeriods
namespace Swell

open Groups Matrix Filter Topology

variable {n T : Type} [DecidableEq n] [Fintype n]

/-- Group on the marking. -/
def group (M : T → MHS n) : Subgroup (GL n ℂ) := ⨆ t, (M t).mt

lemma fiber_le (M : T → MHS n) (t : T) : (M t).mt ≤ group M :=
  le_iSup (fun s => (M s).mt) t

lemma pull_le {S : Type} (M : T → MHS n) (f : S → T) :
    group (M ∘ f) ≤ group M :=
  iSup_le fun s => fiber_le M (f s)

/-- Tensor loci. -/
def loci (M : T → MHS n) : Set (Set T) :=
  {S | ∃ (e : TensorExpr) (v : e.idx n → ℚ),
    S = {t | ∀ z,
      (e.eval ((M t).action z)).val *ᵥ ((↑) ∘ v) = (↑) ∘ v}}

def Outside (M : T → MHS n) (t : T) : Prop :=
  ∀ S ∈ loci M, t ∈ S → ∀ s, s ∈ S

def aug (M : MHS n) : MHS (n ⊕ Unit) := M.sum (MHS.step Unit (-1))

section Disk
variable {B : Type} [Fintype B]

/-- A holomorphic filtration in local coordinates: holomorphic
trivialization as a *filtered bundle*. -/
def FiltrationAt (F : (B → ℂ) → ℤ → Submodule ℂ (n → ℂ)) (x : B → ℂ) : Prop :=
  ∃ g : (B → ℂ) → GL n ℂ,
    (∀ i j, AnalyticAt ℂ (fun y => (g y).val i j) x) ∧
    ∀ᶠ y in 𝓝 x, ∀ i v, ((g y).val *ᵥ v ∈ F y i) ↔ v ∈ F x i

def FilteredAt (M : (B → ℂ) → MHS n) (x : B → ℂ) : Prop :=
  (∀ᶠ y in 𝓝 x, (M y).W = (M x).W) ∧ FiltrationAt (fun y => (M y).F) x

/-- Hodge loci are analytic germs. -/
def CutsAt (M : (B → ℂ) → MHS n) (x : B → ℂ) : Prop :=
  ∀ S ∈ loci M ∪ loci (aug ∘ M),
  ∃ (I : Type) (_ : Fintype I) (f : (B → ℂ) → I → ℂ),
    AnalyticAt ℂ f x ∧ ∀ᶠ y in 𝓝 x, y ∈ S ↔ f y = 0

end Disk

variable [TopologicalSpace T]

/-- Local coordinates around every point witnessing P. A weak
pointed chart suffices, merely sending neighborhoods onto
neighborhoods, continuously near. -/
def Charts
    (P : ∀ {B : Type} [Fintype B], ((B → ℂ) → MHS n) → (B → ℂ) → Prop)
    (M : T → MHS n) : Prop :=
  ∀ t : T, ∃ (B : Type) (_ : Fintype B) (q : (B → ℂ) → T) (x : B → ℂ),
    q x = t ∧ map q (𝓝 x) = 𝓝 t ∧ (∀ᶠ y in 𝓝 x, ContinuousAt q y) ∧ P (M ∘ q) x

/-- Holds e.g. on a marked variation on a connected
manifold, where `FilteredAt` is given in holomorphic charts. -/
structure Breeze (M : T → MHS n) : Prop where
  countable : (loci M ∪ loci (aug ∘ M)).Countable
  closed : ∀ S ∈ loci M ∪ loci (aug ∘ M), IsClosed S ∧
    ((interior S).Nonempty → S = Set.univ)
  many : ∀ᶠ t in residual T, Outside M t ∧ Outside (aug ∘ M) t
  mt : ∀ t, Outside (aug ∘ M) t → (M t).mt = group M
  mt_aug : ∀ t, Outside (aug ∘ M) t → (aug (M t)).mt = group (aug ∘ M)
  mt_of_ballast : ∀ t, Ballast (M t) → Outside M t → (M t).mt = group M

lemma Breeze.eventually_mt {M : T → MHS n} (h : Breeze M) :
    ∀ᶠ t in residual T, (M t).mt = group M :=
  h.many.mono fun t ht => h.mt t ht.2

end Swell

open Swell Groups

class GenericGroup : Prop where
  analytic {n B : Type} [DecidableEq n] [Fintype n] [Fintype B]
    {M : (B → ℂ) → MHS n} {x} : FilteredAt M x → CutsAt M x
  of_cuts {n T : Type} [DecidableEq n] [Fintype n]
    [TopologicalSpace T] [PreconnectedSpace T] {M : T → MHS n} :
    Charts CutsAt M → Breeze M

theorem GenericGroup.breeze [GenericGroup] {n T : Type} [DecidableEq n] [Fintype n]
    [TopologicalSpace T] [PreconnectedSpace T] {M : T → MHS n}
    (h : Charts FilteredAt M) : Breeze M :=
  GenericGroup.of_cuts fun t => by
    obtain ⟨B,_,q,x,e,g,c,f⟩ := h t
    exact ⟨B,‹_›,q,x,e,g,c,GenericGroup.analytic f⟩

end OAI.NumberTheory.Transcendence.GeometricPeriods
