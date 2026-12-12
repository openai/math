module

public import OAI.NumberTheory.Transcendence.Geo.An.ChowBertini
public import OAI.NumberTheory.Transcendence.Geo.An.ChowSection
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import OAI.NumberTheory.Transcendence.Geo.An.LinearPencil
import OAI.NumberTheory.Transcendence.Geo.Proj.Chart
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.Transcendence.Geo.An.Polynomial

/-!
# Extension of high-degree sections

On a smooth cone, every section of sufficiently high degree extends
to a homogeneous polynomial. The idea is that the defect, i.e. the
quotient by sections that extend, gets multiplied by each good
hyperplane form, eventually surjectively by induction on the dimension
of the linear span. This forces it to vanish in high degrees, via
`pencil_fill`.
-/

@[expose] public section

noncomputable section

open Filter Topology Function

namespace OAI.NumberTheory.Transcendence.Analytic.Chow

variable {ι : Type} [Fintype ι]

local notation "V" => ι → ℂ
local notation "D" => (ι → ℂ) →L[ℂ] ℂ

variable {S T : Set (ι → ℂ)} {L : (ι → ℂ) →L[ℂ] ℂ}
variable {d : ℕ}

open MvPolynomial

local notation "R" => MvPolynomial ι ℂ


theorem analyticAt_eval (P : R) (v : V) : AnalyticAt ℂ (fun w ↦ P.eval w) v :=
  (RegAt.mvEval P (regAt_id (k := .hol))).analyticAt

def polynomial (S : Set V) {P : R} (hp : P.IsHomogeneous d) : sections S d :=
  ⟨fun x ↦ P.eval x.val, fun _ ↦ (holAt_iff.mpr (analyticAt_eval P _)).comp regAt_subtype_val,
    fun x y a _ e ↦ by
      dsimp only
      rw [e]
      exact AlgebraicGeometry.PSpace.hom_eval_scale hp _ _ _ (by simp) (by simp)⟩

theorem linear_poly (L : D) : ∃ P : R, P.IsHomogeneous 1 ∧ ∀ v, P.eval v = L v := by
  let b := Pi.basisFun ℂ ι
  refine ⟨∑ i, C (L (b i)) * X i, IsHomogeneous.sum _ _ _ (fun _ _ ↦ isHomogeneous_C_mul_X ..),
    fun v ↦ ?_⟩
  conv_rhs => rw [← b.sum_repr v]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [b, mul_comm]

omit [Fintype ι] in
theorem polynomial_value (d : ℕ) (v : V) (hv : v ≠ 0) (a : ℂ) :
    ∃ P : R, P.IsHomogeneous d ∧ P.eval v = a := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  refine ⟨_, isHomogeneous_C_mul_X_pow (a / v i ^ d) i d, ?_⟩
  rw [map_mul, eval_C, map_pow, eval_X, div_mul_cancel₀ _ (pow_ne_zero _ hi)]

def extending (S : Set V) (d : ℕ) : Submodule ℂ (sections S d) where
  carrier := { f | ∃ P : R, P.IsHomogeneous d ∧ ∀ x : S, P.eval x.val = f.val x }
  zero_mem' := ⟨0, isHomogeneous_zero .., fun _ ↦ map_zero _⟩
  add_mem' := by
    rintro f g ⟨P, hp, ep⟩ ⟨Q, hq, eq⟩
    exact ⟨_, hp.add hq, fun x ↦ by rw [map_add, ep, eq]; rfl⟩
  smul_mem' := by
    rintro a f ⟨P, hp, ep⟩
    exact ⟨_, hp.C_mul a, fun x ↦ by rw [map_mul, eval_C, ep]; rfl⟩

def Extends (S : Set V) (d : ℕ) : Prop := ∀ f, f ∈ extending S d

private theorem thin_extend (h : Cone S) (ht : Thin S) (d : ℕ) :
    FiniteDimensional ℂ (sections S d) ∧ Extends S d := by
  rcases isEmpty_or_nonempty S with hS|⟨⟨x⟩⟩
  · have : Subsingleton (sections S d) := inferInstance
    exact ⟨inferInstance, fun f ↦ Subsingleton.elim 0 f ▸ Submodule.zero_mem _⟩
  obtain ⟨v, hv⟩ := ht
  have inj {f g : sections S d} (he : f.val x = g.val x) : f = g := by
    refine Subtype.ext (funext fun y ↦ ?_)
    obtain ⟨a, ha, e⟩ := h.exists_scalar y (show y.val ∈ ℂ ∙ x.val by rw [h.span_eq x (hv x)]; exact hv y)
    rw [f.property.2 x y a ha e.symm, g.property.2 x y a ha e.symm, he]
  let l : sections S d →ₗ[ℂ] ℂ := ⟨⟨fun f ↦ f.val x, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  refine ⟨FiniteDimensional.of_injective l @inj, fun f ↦ ?_⟩
  obtain ⟨P, hp, ep⟩ := polynomial_value d _ (h.ne_zero x) (f.val x)
  have eq : polynomial S hp = f := inj ep
  rw [← eq]
  exact ⟨P, hp, fun _ ↦ rfl⟩

private theorem stable (d) (L : D) :
    ∀ f ∈ extending S d, times S d L f ∈ extending S (d+1) := by
  obtain ⟨Q, hq, eq⟩ := linear_poly L
  rintro f ⟨P, hp, ep⟩
  exact ⟨_, hp.mul hq, fun x ↦ by rw [map_mul, ep, eq, mul_comm, times_val]⟩

private theorem fills (h : Cone S) (g : Good S L) (he : Extends (slice S L) (d+1))
    (f : sections S (d+1)) :
    ∃ q, f - times S d L q ∈ extending S (d+1) := by
  obtain ⟨P, hp, ep⟩ := he (restrict slice_subset _ f)
  obtain ⟨q, eq⟩ := (h.exact g d (f - polynomial S hp)).mp (by
    rw [map_sub]
    exact sub_eq_zero.mpr (Subtype.ext (funext ep)).symm)
  refine ⟨q, ?_⟩
  rw [eq, sub_sub_cancel]
  exact ⟨P, hp, fun _ ↦ rfl⟩

private theorem extension (h : Cone S) :
    (∀ d, FiniteDimensional ℂ (sections S d)) ∧ ∀ᶠ d in atTop, Extends S d := by
  induction hn : size S using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases ht : Thin S
    · exact ⟨fun d ↦ (thin_extend h ht d).1, .of_forall fun d ↦ (thin_extend h ht d).2⟩
    have hf : ∀ d, FiniteDimensional ℂ (sections S d) := by
      obtain ⟨L, -, hg, hs⟩ := cone_slice h ht 0
      exact h.finite_of_slice hg (ih _ (hs.trans_eq hn) (h.of_good hg) rfl).1
    refine ⟨hf, pencil_fill (fun d ↦ sections S d) (extending S) (times S)
      (fun _ _ _ _ ↦ Subtype.ext (funext fun _ ↦ add_mul ..))
      (fun _ _ _ _ ↦ Subtype.ext (funext fun _ ↦ mul_assoc ..))
      (fun _ _ _ _ ↦ Subtype.ext (funext fun _ ↦ mul_left_comm ..)) stable ?_⟩
    intro χ
    obtain ⟨v, hv⟩ := (Module.evalEquiv ℂ (V)).surjective
      (χ.comp LinearMap.toContinuousLinearMap.toLinearMap)
    obtain ⟨L, e, hg, hs⟩ := cone_slice h ht v
    refine ⟨L, (DFunLike.congr_fun hv L.toLinearMap).symm.trans e, ?_⟩
    have he := (ih _ (hs.trans_eq hn) (h.of_good hg) rfl).2
    filter_upwards [(tendsto_add_atTop_nat 1).eventually he] with d hd using fills h hg hd

theorem Cone.section_finite (h : Cone S) (d : ℕ) :
    FiniteDimensional ℂ (sections S d) :=
  (extension h).1 d

theorem Cone.extension_high (h : Cone S) : ∀ᶠ d in atTop, Extends S d :=
  (extension h).2

end OAI.NumberTheory.Transcendence.Analytic.Chow
