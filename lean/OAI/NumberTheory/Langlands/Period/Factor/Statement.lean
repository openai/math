module
public import OAI.NumberTheory.Langlands.LocalWDDefs
public import OAI.NumberTheory.Langlands.FRep.LocalGeometric.Local
public import OAI.NumberTheory.Langlands.DSt
public import OAI.NumberTheory.Langlands.AbsoluteIndices

/-!
# WD in terms of factors of semistable periods
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Period.Factor

open ArithmeticGeometry.Langlands

open scoped TensorProduct
open Function Module Filter Topology


variable {p : ℕ} [Fact p.Prime]
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (h : (resChar K).val = p)

variable [PeriodRings] [PeriodRingFacts]
variable (X Y : FRep (QpBar p) (AbsGal K)) (H : OpenSubgroup (AbsGal K))

abbrev Space := PT ℚ_[p] (QpBar p) X (BSt p)

abbrev gal := (pGal K p h).comp H.toSubgroup.subtype

abbrev D : Submodule (QpBar p) (Space X) :=
  (X.comp H.toSubgroup.subtype).DSt (gal h H)

/-- Maximal unramified part of fixed field. -/
abbrev base := fixedUnram (gal h H)

/-- Eigenspace factor in period module. -/
def fiber (τ : base h H →ₐ[ℚ_[p]] QpBar p) : Submodule (QpBar p) (Space X) :=
  D h X H ⊓ PT.fiber _ _ _ (BSt.base (gal h H)) τ

abbrev N : Module.End (QpBar p) (Space X) := PT.stMon ..

/-- Frobenius. -/
def F : Space X ≃ₗ[QpBar p] Space X :=
  LinearEquiv.ofBijective (PT.stPhi ..) (PT.stPhi_bijective ..)

/-- Descent action. -/
abbrev descent := X.diag (BSt.rep (pGal K p h))

def W (w : LocalWeil K) (x : Space X) : Space X :=
  descent h X (LocalWeil.toGalois K w)
    ((F X ^ (-(WeilDegree.deg w * absResDegree K))) x)

def Expected : Prop :=
  finrank (QpBar p) (D h X H) = finrank ℚ_[p] (base h H) * X.dim

def Normalizes (w : LocalWeil K) : Prop :=
  LocalWeil.toGalois K w ∈ Subgroup.normalizer (H : Set (AbsGal K))

/-- F preserves D (both ways); N and W preserve each factor where applicable. -/
structure Factors : Prop where
  finite : FiniteDimensional (QpBar p) (D h X H)
  base_finite : FiniteDimensional ℚ_[p] (base h H)
  sum : finrank (QpBar p) (D h X H) = ∑ᶠ τ, finrank (QpBar p) (fiber h X H τ)
  F (x) : F X x ∈ D h X H ↔ x ∈ D h X H
  N (τ x) : x ∈ fiber h X H τ → N X x ∈ fiber h X H τ
  W (w) : Normalizes H w → ∀ τ x, x ∈ fiber h X H τ → W h X w x ∈ fiber h X H τ
  expected : (X.comp H.toSubgroup.subtype).StAdmissible (gal h H) → Expected h X H

/-- γ specifies a factor per H, via restriction. -/
def factor (γ : Gp p) : base h H →ₐ[ℚ_[p]] QpBar p :=
  γ.toAlgHom.comp (base h H).val

variable [LocalWDData]

/-- Map properties for one subgroup and one embedding. -/
structure Realizes (γ : Gp p) (t : Space X →ₗ[QpBar p] X.localWD.r) : Prop where
  scalar (c x) : x ∈ D h X H →
    t (PT.rmul _ _ _ (BSt.base (gal h H) c) x) = factor h H γ c • t x
  N (x) : x ∈ D h X H → t (N X x) = X.localWD.N (t x)
  W (w x) : x ∈ D h X H → t (W h X w x) = X.localWD.r.ρ w (t x)
  injective : Injective (t.domRestrict (fiber h X H (factor h H γ)))
  surjective : Expected h X H → Surjective (t.domRestrict (fiber h X H (factor h H γ)))

/-- Compute localWD on local-geometric X: on any expected-size DSt module,
any factor is isomorphic to our WD via descent-times-inverse-Frobenius
and monodromy (full Weil group action for normal H).
Such H exist arbitrarily small.
Compatibility on morphisms as well for the canonical choice of factor. -/
structure Comparison where
  factor_surjective (H : _) : Surjective (factor h H)
  factors (X : _) (H : _) : Factors h X H
  enough (X : FRep (QpBar p) (AbsGal K)) : X.LocalGeometric →
    ∀ H, ∃ J : OpenSubgroup (AbsGal K), J ≤ H ∧ J.toSubgroup.Normal ∧
      ∀ H' ≤ J, Expected h X H'
  map (X : FRep (QpBar p) (AbsGal K)) (hx : X.LocalGeometric) (γ : Gp p) :
    Space X →ₗ[QpBar p] X.localWD.r
  realizes (X : _) (hx γ) (H : _) : Realizes h X H γ (map X hx γ)
  natural (X Y : FRep (QpBar p) (AbsGal K)) (hx hy) (H : _) (f : X.Hom Y) (x) :
    x ∈ D h X H →
      map Y hy 1 (PT.map f.toLinearMap LinearMap.id x) =
        (X.localWDMap f).r (map X hx 1 x)
