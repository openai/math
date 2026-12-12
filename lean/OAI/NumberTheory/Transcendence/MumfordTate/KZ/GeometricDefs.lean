module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.FieldsDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.CocharDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.DegreeDefs

/-!
# KZ periods on geometric systems

P1 intro and §§A.6–A.7, notably prop:A-degree (units in separate spec).
For the application take pp = comparisonPP as in G.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.KZ

open Set Filter Topology Matrix


open MumfordTate Groups Degree

variable {n : Type} [DecidableEq n] [Fintype n]

/-- Function on GL given by polynomial in entries and inverse entries. -/
def ev (p : Poly n) (h : GL n ℂ) : ℂ := MvPolynomial.aeval (glEntries h) p

/-- Inverse torsor attached to comparison P: invert on the locus
(the smallest closed subvariety over qbar containing P). -/
def T (P : GL n ℂ) : Set (GL n ℂ) :=
  {h | ∀ p, ev p P = 0 → ev p h⁻¹ = 0}

variable {K : IntermediateField ℚ ℂ}

/-- Claims on that torsor including the degree bound
(on every presentation by an element of its coordinate ring).
Here P is normally X.P. -/
structure OnT (X : Sys K n) (P : GL n ℂ) : Prop where
  /-- T indeed torsor. -/
  torsor : T P = {h | h * P ∈ X.mt RI.hod}
  /-- Faithful evaluation of coordinate ring elements into the localized KZ ring. -/
  faithful (p q : Poly n) : ev p P⁻¹ = ev q P⁻¹ ↔ ∀ h ∈ T P, ev p h = ev q h
  mem (p : Poly n) : ev p P⁻¹ ∈ localized
  entries (i j : n) : P i j ∈ periodField
  /-- Degree for translates of any conjugate of any Hodge cocharacter. -/
  degree (p : Poly n) (d : ℕ) (hp : ev p P⁻¹ ∈ integralSpan d)
    (μ : ℂˣ →* GL n ℂ) (hμ : ∀ t, μ t ∈ X.mt RI.hod) (hs : GrSplitting (X.F RI.hod) μ)
    (σ : GalC) (g h : GL n ℂ) (hg : g ∈ X.mt RI.hod) (hh : h ∈ T P) :
    (∀ t : ℂˣ, g * twist σ (μ (twist σ.symm t)) * h ∈ T P) ∧
      HasDegree (fun t => ev p (g * twist σ (μ (twist σ.symm t)) * h)) d

structure GeometricResult : Prop where
  /-- Period field identification. -/
  field (pp : Deep.PP) : (Geometric pp).periodField = periodField
  /-- Degree bound. -/
  onT (pp : Deep.PP) (K : IntermediateField ℚ ℂ) [NumberField K]
    {n : Type} [DecidableEq n] [Fintype n] (X : Sys K n) (hX : Geometric pp K X) :
    OnT X X.P
  /-- Also allowing arbitrary algebraic de Rham bases. -/
  afterChange (pp : Deep.PP) (K : IntermediateField ℚ ℂ) [NumberField K]
    {n : Type} [DecidableEq n] [Fintype n] (X : Sys K n) (hX : Geometric pp K X)
    (A : GL n ℂ) (hA : ∀ i j, A i j ∈ qbar) :
    OnT X (A * X.P)
  /-- Each value from the localized KZ ring is so realized (even by a single entry). -/
  realized (pp : Deep.PP) (K : IntermediateField ℚ ℂ) [NumberField K]
    (z : ℂ) (h : z ∈ localized) :
    ∃ (n : FI) (X : Sys K n), Geometric pp K X ∧
      (∃ p, ev p X.P⁻¹ = z) ∧ (∃ i j, X.P i j = z)
  span (d : ℕ) :
    (∀ x : ℝ, IsRealPeriodIn d x → (x : ℂ) ∈ integralSpan d) ∧
    (∀ z : ℂ, IsRealPeriodIn d z.re → IsRealPeriodIn d z.im → z ∈ integralSpan d) ∧
    ((integralSpan d : Set ℂ) ⊆ periodRing) ∧
    periodRing ≤ localized

end OAI.NumberTheory.Transcendence.KZ
