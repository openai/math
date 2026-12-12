module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.PrimitivePeriodFamilies
public import OAI.NumberTheory.Transcendence.IteratedPeriods.AffineMarkings
public import OAI.NumberTheory.Transcendence.IteratedPeriods.PolynomialConnection
public import OAI.NumberTheory.Transcendence.Groups.Lie.Defs
public import OAI.NumberTheory.Transcendence.Groups.RSys.Block

/-!
# Differential comparison for geometric period families

A comparison chart keeps its marking, its local presentation, and its
horizontal connection. The joint differential theorem identifies the
possible discrepancies with the Lie algebra of the Hodge action and
describes the Hodge loci on a covered marking space.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Groups Matrix Set Filter Topology

structure JointComparisonChart (R : SystemRecipe) (n : Type) [DecidableEq n] [Fintype n] where
  K : IntermediateField ℚ ℂ
  A : Type
  [ring : CommRing A]
  [alg : Algebra K A]
  B : Type
  [fin : Fintype B]
  a : B → A
  T : Type
  [topo : TopologicalSpace T]
  x : T → AffineComplexPoint K A
  marking : AffineMarking a x
  X : T → RSys ⊤ HT n
  presentation : LocalPeriodPresentation (primitivePeriodFamilies R) x X
  ω : Matrix n n Ω[A⁄K]
  horizontal : IsHorizontalOnDisks x (fun t => (X t).P.val) ω

attribute [instance] JointComparisonChart.ring JointComparisonChart.alg JointComparisonChart.fin JointComparisonChart.topo

abbrev HodgeAction (n : Type) [DecidableEq n] [Fintype n] := HT → GL n ℂ

variable {R : SystemRecipe} {n : Type} [DecidableEq n] [Fintype n]

def mumfordTateGroupOfAction (u : HodgeAction n) : Subgroup (GL n ℂ) :=
  zSubgroupClosureOver ℚ (range u)

/-- Adjoin the Tate summand. -/
def withTateAction (u : HodgeAction n) : HodgeAction (n ⊕ Unit) :=
  fun z => glSum (u z, (archTate ⊤).T z)

/-- Chart data retained for stating conclusions uniformly.
These will occur only with actual inputs (`JointComparisonChart.periodData` or `productPeriodData`). -/
structure JointPeriodData (n : Type) [DecidableEq n] [Fintype n] where
  T : Type
  [topo : TopologicalSpace T]
  B : Type
  [fin : Fintype B]
  coordinates : T → B → ℂ
  action : T → HodgeAction n
  discrepancy : T → Derivation ℚ ℂ ℂ → Matrix n n ℂ

attribute [instance] JointPeriodData.topo JointPeriodData.fin

/-- The comparison differential of §J3, on entrywise values and an
ordinary evaluation of Kähler forms on the point-direction. -/
def JointComparisonChart.discrepancy (P : JointComparisonChart R n) (t : P.T) (δ : Derivation ℚ ℂ ℂ) :
    Matrix n n ℂ :=
  let c := (P.X t).P.val
  let v := fieldDerivationTangent (fun z => P.marking.field_le_qbar z.property) (P.x t) δ
  c⁻¹ * (c.map δ + P.ω.map (contractTangent (P.x t) v) * c)

def JointComparisonChart.periodData (P : JointComparisonChart R n) : JointPeriodData n where
  T := P.T
  B := P.B
  coordinates t := P.x t ∘ P.a
  action t := (P.X t).T
  discrepancy := P.discrepancy

section Product

variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable {m : ι → Type} [∀ i, DecidableEq (m i)] [∀ i, Fintype (m i)]

/-- Simultaneous torus actions, on a product of marking spaces. -/
def productHodgeAction {T : ι → Type} (τ : ∀ i, T i → HodgeAction (m i))
    (t : ∀ i, T i) : HodgeAction (Σ i, m i) :=
  fun z => glBlock (fun i => τ i (t i) z)

def productPeriodData (P : ∀ i, JointComparisonChart R (m i)) : JointPeriodData (Σ i, m i) where
  T := ∀ i, (P i).T
  B := Σ i, (P i).B
  coordinates t b := (P b.1).periodData.coordinates (t b.1) b.2
  action := productHodgeAction (fun i => (P i).periodData.action)
  discrepancy t δ := blockDiagonal' (fun i => (P i).discrepancy (t i) δ)

end Product

/-- A weak genericity condition. In particular satisfied by any
point where vanishing of a qbar polynomial implies vanishing everywhere
on this coordinate chart (or on the whole affine variety). -/
def JointPeriodData.IsGeneric (L : JointPeriodData n) (t : L.T) : Prop :=
  ∀ p : MvPolynomial L.B ℚ, MvPolynomial.aeval (L.coordinates t) p = 0 →
    ∀ᶠ v in 𝓝 t, MvPolynomial.aeval (L.coordinates v) p = 0

variable {T : Type}

def hodgeLoci (τ : T → HodgeAction n) : Set (Set T) :=
  {S | ∃ (e : TensorExpr) (v : e.idx n → ℚ),
    S = {t | ∀ z,
      (e.eval (τ t z)).val *ᵥ ((↑) ∘ v) = (↑) ∘ v}}

def AvoidsProperHodgeLoci (τ : T → HodgeAction n) (t : T) : Prop :=
  ∀ S ∈ hodgeLoci τ, t ∈ S → ∀ s, s ∈ S

/-- The Hodge hodgeLoci for genericity are taken with Tate adjoined. -/
def IsHodgeGeneric (τ : T → HodgeAction n) (t : T) : Prop :=
  AvoidsProperHodgeLoci (withTateAction ∘ τ) t

/-- Value of the generic group, as a group. -/
def genericMumfordTateGroup (τ : T → HodgeAction n) : Subgroup (GL n ℂ) :=
  ⨆ t, mumfordTateGroupOfAction (τ t)

/-- Optional strengthening: a constant rational Tate summand. -/
def HasTateSummand (τ : T → HodgeAction n) : Prop :=
  ∃ (i : Matrix n Unit ℂ) (p : Matrix Unit n ℂ),
    IsRationalPoint ℚ i ∧ IsRationalPoint ℚ p ∧
    p * i = 1 ∧
    ∀ t z,
      i * ((archTate ⊤).T z).val = (τ t z).val * i ∧
      p * (τ t z).val = ((archTate ⊤).T z).val * p

def JointPeriodData.IsLocallyAnalytic (L : JointPeriodData n) (S : Set L.T) : Prop :=
  ∀ t, ∃ (k : ℕ) (f : (L.B → ℂ) → Fin k → ℂ),
    AnalyticAt ℂ f (L.coordinates t) ∧
    ∀ᶠ s in 𝓝 t, s ∈ S ↔ f (L.coordinates s) = 0

variable [TopologicalSpace T] {P : Type 1}

structure JointPeriodData.Presents (L : JointPeriodData n) (τ : T → HodgeAction n) (f : L.T → T) : Prop where
  isLocalHomeomorph : IsLocalHomeomorph f
  agree (t) : τ (f t) = L.action t

/-- The covering condition on a whole marking space. -/
def IsCoveredBy (periodData : P → JointPeriodData n) (τ : T → HodgeAction n) : Prop :=
  ∀ t, ∃ (p : P), ∃ f, (periodData p).Presents τ f ∧ t ∈ range f

structure HodgeLocusFacts (periodData : P → JointPeriodData n) (τ : T → HodgeAction n) : Prop where
  countable : (hodgeLoci (withTateAction ∘ τ)).Countable
  analytic (p : P) {f} (hf : (periodData p).Presents τ f) :
    ∀ S ∈ hodgeLoci (withTateAction ∘ τ), (periodData p).IsLocallyAnalytic (f ⁻¹' S)
  dense : Dense {t | IsHodgeGeneric τ t}
  general (p : P) {f} (hf : (periodData p).Presents τ f)
      {t} (ht : (periodData p).IsGeneric t) : IsHodgeGeneric τ (f t)
  mt_eq {t} (ht : IsHodgeGeneric τ t) : mumfordTateGroupOfAction (τ t) = genericMumfordTateGroup τ
  countable₀ : (hodgeLoci τ).Countable
  analytic₀ (p : P) {f} (hf : (periodData p).Presents τ f) :
    ∀ S ∈ hodgeLoci τ, (periodData p).IsLocallyAnalytic (f ⁻¹' S)
  outside {t} (ht : mumfordTateGroupOfAction (τ t) = genericMumfordTateGroup τ) : AvoidsProperHodgeLoci τ t
  mt_eq₀ (summand : HasTateSummand τ) {t} (ht : AvoidsProperHodgeLoci τ t) : mumfordTateGroupOfAction (τ t) = genericMumfordTateGroup τ

attribute [local instance 100] LieRing.ofAssociativeRing

structure DifferentialComparison (periodData : P → JointPeriodData n) : Prop where
  /-- (DPS) at *every* point. -/
  atPoint (p : P) (t : (periodData p).T) :
    range ((periodData p).discrepancy t) = SetLike.coe (lieOf (mumfordTateGroupOfAction ((periodData p).action t)))
  onCover {T : Type} [TopologicalSpace T] [PreconnectedSpace T]
      {τ : T → HodgeAction n} (cov : IsCoveredBy periodData τ) : HodgeLocusFacts periodData τ

structure ProductComparisonRules (R : SystemRecipe)
    {ι : Type} [DecidableEq ι] [Fintype ι] {m : ι → Type}
    [∀ i, DecidableEq (m i)] [∀ i, Fintype (m i)]
    {S : ι → Type} [∀ i, TopologicalSpace (S i)]
    (τ : ∀ i, S i → HodgeAction (m i)) : Prop where
  shows (p : ∀ i, JointComparisonChart R (m i)) (f : ∀ i, (p i).T → S i)
      (hf : ∀ i, (p i).periodData.Presents (τ i) (f i)) :
    (productPeriodData p).Presents (productHodgeAction τ) (fun t i => f i (t i))
  covered (cov : ∀ i, IsCoveredBy (JointComparisonChart.periodData (R := R)) (τ i)) :
    IsCoveredBy (productPeriodData (R := R)) (productHodgeAction τ)

structure JointDifferentialTheorem (R : SystemRecipe) : Prop where
  single (n : Type) [DecidableEq n] [Fintype n] :
    DifferentialComparison (JointComparisonChart.periodData (R := R) (n := n))
  tuple {ι : Type} [DecidableEq ι] [Fintype ι] (m : ι → Type)
    [∀ i, DecidableEq (m i)] [∀ i, Fintype (m i)] :
    DifferentialComparison (productPeriodData (R := R) (m := m))
  product {ι : Type} [DecidableEq ι] [Fintype ι] {m : ι → Type}
    [∀ i, DecidableEq (m i)] [∀ i, Fintype (m i)]
    {S : ι → Type} [∀ i, TopologicalSpace (S i)]
    (τ : ∀ i, S i → HodgeAction (m i)) :
    ProductComparisonRules R τ

/-- Reading the two clauses at a generic point of the base. -/
lemma DifferentialComparison.atGeneric {periodData : P → JointPeriodData n} (h : DifferentialComparison periodData)
    [PreconnectedSpace T] {τ : T → HodgeAction n} (cov : IsCoveredBy periodData τ)
    {p : P} {f} (hf : (periodData p).Presents τ f) {t} (ht : (periodData p).IsGeneric t) :
    mumfordTateGroupOfAction (τ (f t)) = genericMumfordTateGroup τ ∧
    range ((periodData p).discrepancy t) = SetLike.coe (lieOf (genericMumfordTateGroup τ)) := by
  have g := h.onCover cov
  have e := g.mt_eq (g.general p hf ht)
  exact ⟨e, by rw [h.atPoint, ← hf.agree, e]⟩

end OAI.NumberTheory.Transcendence.IteratedPeriods
