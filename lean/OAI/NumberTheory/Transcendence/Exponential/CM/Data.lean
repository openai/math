module

public import OAI.NumberTheory.Transcendence.Shared.TatePeriod
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive
public import OAI.NumberTheory.Transcendence.MixedTate.AV.LatticeQ
public import OAI.NumberTheory.Transcendence.MixedTate.AV.LieMap
public import OAI.NumberTheory.Transcendence.Exponential.MClass
public import OAI.NumberTheory.Transcendence.Exponential.CM.Label

/-!
# CM data, periods, monomials

Definitions for EP (paper 3), Intro def:cm, App eq:App-label.
We use the universal vector extension model of the de Rham realization:
dual Lie algebra and the period lattice pairing. The identification with
the de Rham and Betti periods is a proof obligation. Abelian varieties here
use the projective definition.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential
open CategoryTheory AlgebraicGeometry Module NumberField
open scoped TensorProduct

/-- Complex CM fibre/base point. -/
abbrev cmPt : (Sp qbar).pt ℂ := Sp.pt (algebraMap qbar ℂ)

/-- Complex-linear forms on Lie which are algebraic in the sense
of being defined over qbar. -/
def LieAlgebraic {G : AGp (Sp qbar)} (ω : G.Lie cmPt →ₗ[ℂ] ℂ) : Prop :=
  ∀ v, ω (G.extend cmPt v) ∈ qbar

/-- An abelian variety over qbar with an action up to isogeny
of a CM field of degree twice its dimension. -/
structure CMData (E : Type) [Field E] [NumberField E] [IsCMField E] where
  A : AGp (Sp qbar)
  av : A.AbVar
  degree : finrank ℚ E = 2 * A.dim
  action : E →+* ℚ ⊗[ℤ] A.End

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

namespace CMData

variable (D : CMData E) (x : E →+* ℂ)

/-- f represents r. Eigenvector conditions are tested for such pairs,
thus avoiding explicit denominators. -/
def Acts (f : D.A.End) (r : E) : Prop :=
  D.action r = (1 : ℚ) ⊗ₜ[ℤ] f

/-- Holomorphic eigencondition on a differential. -/
def HolEigen (ω : D.A.Lie cmPt →ₗ[ℂ] ℂ) : Prop :=
  ∀ f r, D.Acts f r → ∀ v, ω (f.d cmPt v) = x r * ω v

/-- The embedding occurs on holomorphic differentials. -/
def Hol : Prop :=
  ∃ ω, D.HolEigen x ω ∧ ω ≠ 0

/-- Eigencondition on a form on a universal vector extension,
tested with lifts of endomorphisms. -/
def Eigen (U : D.A.VecExt) (ω : U.total.Lie cmPt →ₗ[ℂ] ℂ) : Prop :=
  ∀ f r, D.Acts f r → ∀ g : U.total.End, g ≫ U.p = U.p ≫ f →
    ∀ v, ω (g.d cmPt v) = x r * ω v

/-- Nonzero period of a de Rham eigenform on a rational cycle,
in the universal vector extension description. -/
def Eigenperiod (p : ℂ) : Prop :=
  p ≠ 0 ∧ ∃ U : D.A.VecExt, U.Universal ∧
    ∃ (ω : U.total.Lie cmPt →ₗ[ℂ] ℂ), LieAlgebraic ω ∧ D.Eigen x U ω ∧
      ∃ v ∈ U.total.latticeQ cmPt, ω v = p

lemma Eigenperiod.ne {D : CMData E} {x p} (h : D.Eigenperiod x p) : p ≠ 0 :=
  h.1

open Classical in
/-- CM period label of x. -/
def label (g : GQ) : ℚ := if D.Hol (actEmb g x) then 1 else 0

open Classical in
lemma label_apply (g : GQ) :
    D.label x g = if D.Hol (actEmb g x) then 1 else 0 := rfl

def HasType (p : CMType E) : Prop :=
  ∀ y, D.Hol y ↔ y ∈ p

lemma HasType.label_eq {D : CMData E} {p : CMType E}
    (h : D.HasType p) (x : E →+* ℂ) : D.label x = p.label x := by
  funext g
  by_cases ht : actEmb g x ∈ p
  · simp [label_apply, CMType.label_apply, CMType.delta, ht, (h _).mpr ht]
  · simp [label_apply, CMType.label_apply, CMType.delta, ht, (h _).not.mpr ht]

end CMData

/-- A CM eigenperiod, allowing all CM data and embeddings. -/
def IsEigenperiod (p : ℂ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsCMField E) (D : CMData E) (x : E →+* ℂ),
    D.Eigenperiod x p

lemma CMData.Eigenperiod.isEigenperiod {D : CMData E} {x p}
    (h : D.Eigenperiod x p) : IsEigenperiod p :=
  ⟨_, _, _, _, _, _, h⟩

lemma IsEigenperiod.ne {p : ℂ} (h : IsEigenperiod p) : p ≠ 0 := by
  obtain ⟨_, _, _, _, _, _, hp⟩ := h
  exact hp.ne

/-- Rational span of CM eigenperiods and the Tate period. -/
def cmSpace : Submodule ℚ MClass :=
  Submodule.span ℚ (mclass '' insert tatePeriod {p | IsEigenperiod p})

lemma IsEigenperiod.mem_cmSpace {p : ℂ} (h : IsEigenperiod p) :
    mclass p ∈ cmSpace :=
  Submodule.subset_span ⟨p, Set.mem_insert_of_mem _ h, rfl⟩

lemma CMData.Eigenperiod.mem_cmSpace {D : CMData E} {x p} (h : D.Eigenperiod x p) :
    mclass p ∈ cmSpace :=
  h.isEigenperiod.mem_cmSpace

lemma tate_mem_cmSpace : mclass tatePeriod ∈ cmSpace :=
  Submodule.subset_span ⟨_, Set.mem_insert _ _, rfl⟩

lemma cmSpace_le {V : Submodule ℚ MClass} (ht : mclass tatePeriod ∈ V)
    (he : ∀ p, IsEigenperiod p → mclass p ∈ V) : cmSpace ≤ V := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨p, hp, rfl⟩
  rcases hp with rfl | hp
  · exact ht
  · exact he _ hp

/-- Identification with the saturation C from EP def:cm (monomials).
Here `MClass.generated` includes all nonzero algebraic numbers. -/
lemma mem_cmSpace_iff (u : ℂˣ) :
    mclass u ∈ cmSpace ↔
    ∃ n : ℕ, 0 < n ∧ u ^ n ∈ MClass.generated (insert tatePeriod {p | IsEigenperiod p}) :=
  MClass.mem_span_iff_pow_mem

/-- A linear map extending the CM label rule. Only its restriction
to `cmSpace` matters. We do not include injectivity here. -/
structure IsLabel (L : MClass →ₗ[ℚ] (GQ → ℚ)) : Prop where
  tate : L (mclass tatePeriod) = 1
  eigenperiod {E : Type} [Field E] [NumberField E] [IsCMField E]
    {D : CMData E} {x p} : D.Eigenperiod x p → L (mclass p) = D.label x

lemma IsLabel.eqOn {L L' : MClass →ₗ[ℚ] (GQ → ℚ)} (h : IsLabel L) (h' : IsLabel L') :
    Set.EqOn L L' cmSpace := by
  suffices cmSpace ≤ L.eqLocus L' from fun _ hx => this hx
  refine cmSpace_le (show L _ = L' _ from h.tate.trans h'.tate.symm) ?_
  rintro p ⟨_, _, _, _, _, _, hp⟩
  exact (h.eigenperiod hp).trans (h'.eigenperiod hp).symm

/-- Whether a nonzero number is an eigenperiod depends only on its class. -/
lemma CMData.Eigenperiod.of_mclass_eq {D : CMData E} {x p q}
    (hp : D.Eigenperiod x p) (hq : q ≠ 0) (he : mclass q = mclass p) :
    D.Eigenperiod x q := by
  obtain ⟨c, rfl⟩ := (mclass_eq_mul hq hp.ne).mp he
  obtain ⟨-, U, hU, ω, ha, hω, v, hv, rfl⟩ := hp
  refine ⟨hq, U, hU, (c : ℂ) • ω, fun v => qbar.mul_mem c.property (ha v), ?_, v, hv, rfl⟩
  intro f r hf g hg w
  rw [LinearMap.smul_apply, LinearMap.smul_apply, hω f r hf g hg]
  exact mul_left_comm ..

end OAI.NumberTheory.Transcendence.Exponential
