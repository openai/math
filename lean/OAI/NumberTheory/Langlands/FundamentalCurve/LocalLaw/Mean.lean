module

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Mean values on compact spaces

Positive normalized real linear functionals on continuous functions.
We mainly use these instead of probability measures in the slit argument
to minimize measurability and conditional-distribution bookkeeping.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

/-- Mean value. -/
structure Mean (X : Type*) [TopologicalSpace X] where
  onC : C(X, ℝ) → ℝ
  addC (f g) : onC (f + g) = onC f + onC g
  smulC (a : ℝ) (f) : onC (a • f) = a * onC f
  constC (a : ℝ) : onC (ContinuousMap.const _ a) = a
  nonnegC (f) : (∀ x, 0 ≤ f x) → 0 ≤ onC f

namespace Mean

variable {X : Type*} [TopologicalSpace X]

def linearC (m : Mean X) : C(X, ℝ) →ₗ[ℝ] ℝ where
  toFun := m.onC
  map_add' := m.addC
  map_smul' := m.smulC

/-- A fixed linear projection onto continuous functions. -/
def toContinuous : (X → ℝ) →ₗ[ℝ] C(X, ℝ) :=
  (ContinuousMap.coeFnLinearMap ℝ).leftInverse

lemma toContinuous_coe (f : C(X, ℝ)) : toContinuous (f : X → ℝ) = f :=
  LinearMap.leftInverse_apply_of_inj (f := ContinuousMap.coeFnLinearMap ℝ)
    (LinearMap.ker_eq_bot.mpr DFunLike.coe_injective) f

def linear (m : Mean X) : (X → ℝ) →ₗ[ℝ] ℝ :=
  m.linearC.comp toContinuous

variable (m : Mean X)

/-- On a continuous function, `expect` applies the mean.
On discontinuous functions its value is arbitrary except that
it's linear and factors through the fixed projection `toContinuous`. -/
def expect (f : X → ℝ) : ℝ := m.linear f

lemma expect_coe (f : C(X, ℝ)) : m.expect f = m.onC f := congrArg m.onC (toContinuous_coe f)

lemma congr {f g : X → ℝ} (h : ∀ x, f x = g x) : m.expect f = m.expect g :=
  congrArg m.expect (funext h)

@[simp] lemma expect_const (a : ℝ) : m.expect (fun _ => a) = a :=
  (expect_coe ..).trans (m.constC a)

lemma expect_add (f g : X → ℝ) :
    m.expect (fun x => f x + g x) = m.expect f + m.expect g :=
  map_add m.linear f g

lemma expect_neg (f : X → ℝ) :
    m.expect (fun x => -f x) = -m.expect f :=
  map_neg m.linear f

lemma expect_sub (f g : X → ℝ) :
    m.expect (fun x => f x - g x) = m.expect f - m.expect g :=
  map_sub m.linear f g

lemma expect_const_mul (a : ℝ) (f : X → ℝ) :
    m.expect (fun x => a * f x) = a * m.expect f :=
  map_smul m.linear a f

lemma expect_mul_const (f : X → ℝ) (a : ℝ) :
    m.expect (fun x => f x * a) = m.expect f * a := by
  simpa only [mul_comm a] using m.expect_const_mul a f

lemma expect_div (f : X → ℝ) (a : ℝ) :
    m.expect (fun x => f x / a) = m.expect f / a := by
  simp only [div_eq_mul_inv, expect_mul_const]

lemma expect_sum {ι : Type*} (s : Finset ι) (f : ι → X → ℝ) :
    m.expect (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, m.expect (f i) := by
  simpa only [expect, ← Finset.sum_apply] using map_sum m.linear f s

lemma nonneg {f : X → ℝ} (cf : Continuous f) (hf : ∀ x, 0 ≤ f x) : 0 ≤ m.expect f :=
  (m.expect_coe ⟨f, cf⟩).symm ▸ m.nonnegC _ hf

lemma mono {f g : X → ℝ} (cf : Continuous f) (cg : Continuous g) (h : ∀ x, f x ≤ g x) :
    m.expect f ≤ m.expect g := by
  rw [← sub_nonneg, ← m.expect_sub]
  exact m.nonneg (cg.sub cf) fun x => sub_nonneg.mpr (h x)

lemma le {f : X → ℝ} {c : ℝ} (cf : Continuous f) (h : ∀ x, f x ≤ c) :
    m.expect f ≤ c := (m.mono cf continuous_const h).trans_eq (m.expect_const _)

lemma ge {f : X → ℝ} {c : ℝ} (cf : Continuous f) (h : ∀ x, c ≤ f x) :
    c ≤ m.expect f := (m.expect_const _).symm.trans_le (m.mono continuous_const cf h)

lemma abs_le {f : X → ℝ} {c : ℝ} (cf : Continuous f) (h : ∀ x, |f x| ≤ c) : |m.expect f| ≤ c :=
  _root_.abs_le.mpr ⟨m.ge cf fun x => (_root_.abs_le.mp (h x)).1,
    m.le cf fun x => (_root_.abs_le.mp (h x)).2⟩

include m in
lemma nonempty : Nonempty X := by
  by_contra h
  exact zero_lt_one.not_ge (m.expect_const 1 ▸ m.le (continuous_const (y := 1))
    (fun x => (h ⟨x⟩).elim))

lemma onC_injective : Function.Injective (@onC X _) := by
  rintro ⟨f⟩ ⟨g⟩ h; change f = g at h; subst h; rfl

lemma ext {m n : Mean X} (h : ∀ f, Continuous f → m.expect f = n.expect f) : m = n :=
  onC_injective <| funext fun f => by
    rw [← m.expect_coe, ← n.expect_coe]; exact h f f.continuous

/-- Full support. -/
def Full : Prop :=
  ∀ f, Continuous f → (∀ x, 0 ≤ f x) → (∃ x, 0 < f x) → 0 < m.expect f

instance : TopologicalSpace (Mean X) := TopologicalSpace.induced onC inferInstance

end Mean

/-- A space of outcomes and a mean of full support. -/
structure Ensemble where
  space : Type
  [top : TopologicalSpace space]
  [compact : CompactSpace space]
  [t2 : T2Space space]
  mean : Mean space
  full : mean.Full

attribute [instance] Ensemble.top Ensemble.compact Ensemble.t2

instance (E : Ensemble) : Nonempty E.space := E.mean.nonempty

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
