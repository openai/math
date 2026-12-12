module

public import OAI.NumberTheory.Transcendence.Geo.An.HolRing
public import OAI.NumberTheory.Transcendence.Geo.Smooth.RingTangentDefs
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import OAI.NumberTheory.Transcendence.Geo.An.Henselian
import OAI.NumberTheory.Transcendence.Geo.An.Hadamard

/-!
# Differencing holomorphic operations

Algebraic consequences of analytic divided differences in holomorphic rings:
ideal congruence and chain rule on tangent vectors.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic.HolRing

open Filter Topology

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
  [HolRing A] [HolRing B] {ι : Type} [Fintype ι]

theorem op_algebraMap {f : (ι → ℂ) → ℂ} {x : ι → ℂ}
    (hf : AnalyticAt ℂ f x) :
    op f (algebraMap ℂ A ∘ x) = algebraMap ℂ A (f x) := by
  simpa only [op_const, Function.comp_def] using
    (op_comp (g := fun _ => x) (v := (0 : ι → A)) hf analyticAt_const).symm

/-- The initial map. -/
def initial (A : Type*) [CommRing A] [Algebra ℂ A] [HolRing A] : Hom ℂ A :=
  Hom.ofAlgHom (Algebra.ofId _ _) (fun x => value.commutes x)
    (fun f x hf => by
      change AnalyticAt ℂ f x at hf
      rw [op_complex hf]
      exact (op_algebraMap hf).symm)

@[simp] theorem initial_apply (x : ℂ) : initial A x = algebraMap ℂ A x := rfl

private theorem pi_expansion (L : (ι → ℂ) →L[ℂ] ℂ) (x : ι → ℂ) :
    L x = ∑ i, x i * L (Pi.basisFun ℂ ι i) := by
  simpa only [map_sum, map_smul, smul_eq_mul, Pi.basisFun_repr] using
    congrArg L ((Pi.basisFun ℂ ι).sum_repr x).symm

theorem op_sub_op {u v : ι → A} (he : value ∘ v = value ∘ u) {f : (ι → ℂ) → ℂ}
    (hf : AnalyticAt ℂ f (value ∘ u)) :
    ∃ w : ι → A, op f u - op f v = ∑ i, (u i - v i) * w i ∧
      ∀ x : ι → ℂ, fderiv ℂ f (value ∘ u) x = ∑ i, x i * value (w i) := by
  let a := Sum.elim u v
  let p := value ∘ a
  let U (z : ι ⊕ ι → ℂ) := z ∘ Sum.inl
  let V (z : ι ⊕ ι → ℂ) := z ∘ Sum.inr
  have hU : AnalyticAt ℂ U p := .pi (fun i => analyticAt_coord _)
  have hV : AnalyticAt ℂ V p := .pi (fun i => analyticAt_coord _)
  have he' : V p = value ∘ u := he
  have hfV : AnalyticAt ℂ f (V p) := he'.symm ▸ hf
  let W i z := divDiff f (U z) (V z) (Pi.basisFun ℂ ι i)
  have hW i : AnalyticAt ℂ (W i) p :=
    ((ContinuousLinearMap.apply ℂ ℂ (Pi.basisFun ℂ ι i)).analyticAt _).comp
      ((divDiff_analyticAt hf).comp_of_eq (hU.prod hV) (Prod.ext rfl he'))
  refine ⟨fun i => op (W i) a, ?_, fun x => ?_⟩
  have hD (i : ι) : AnalyticAt ℂ (fun z => z (Sum.inl i) - z (Sum.inr i)) p :=
    (analyticAt_coord _).sub (analyticAt_coord _)
  · have d : (fun z => f (U z) - f (V z)) =ᶠ[𝓝 p]
        (fun z => ∑ i, (U z i - V z i) * W i z) := by
      have hh := (hU.prod hV).continuousAt.tendsto
      change Tendsto _ _ (𝓝 (U p, V p)) at hh
      rw [he'] at hh
      filter_upwards [hh.eventually (divDiff_eventually hf)] with z hz
      exact hz.symm.trans (pi_expansion _ _)
    calc
      _ = op (fun z => f (U z) - f (V z)) a :=
        (congrArg₂ (· - ·) (op_reindex Sum.inl f a hf).symm
            (op_reindex Sum.inr f a hfV).symm).trans
          (op_sub (hf.comp_of_eq hU rfl) (hfV.comp hV)).symm
      _ = ∑ i, op (fun z => (U z i - V z i) * W i z) a :=
        (op_congr d).trans (op_sum fun i _ =>
          (hD i).mul (hW i))
      _ = _ := Finset.sum_congr rfl fun i _ => by
        unfold U V
        simp only [Function.comp_apply]
        rw [op_mul (hD i) (hW i),
          op_sub (analyticAt_coord _) (analyticAt_coord _), op_coord, op_coord]
        rfl
  · have hU' : U (value ∘ a) = value ∘ u := rfl
    have hV' : V (value ∘ a) = value ∘ u := he'
    simp only [value_op (hW _), W, hU', hV', divDiff_self]
    exact pi_expansion _ _

theorem op_sub_const {u : ι → A} {f : (ι → ℂ) → ℂ} (hf : AnalyticAt ℂ f (value ∘ u)) :
    ∃ w : ι → A, op f u - algebraMap ℂ A (f (value ∘ u)) =
      ∑ i, (u i - algebraMap ℂ A (value (u i))) * w i ∧
      ∀ x : ι → ℂ, fderiv ℂ f (value ∘ u) x = ∑ i, x i * value (w i) := by
  rw [← op_algebraMap hf]
  exact op_sub_op (u := u) (v := algebraMap ℂ A ∘ value ∘ u)
    (funext fun i => value.commutes _) hf

theorem value_mem {I : Ideal A} (hI : I ≠ ⊤) {a : A} (ha : a ∈ I) : value a = 0 := by
  by_contra h
  exact hI (Ideal.eq_top_of_isUnit_mem _ ha (isUnit_iff.mpr h))

theorem op_sub_mem {I : Ideal A} {u v : ι → A} (h : ∀ i, u i - v i ∈ I)
    (f : (ι → ℂ) → ℂ) : op f u - op f v ∈ I := by
  by_cases hI : I = ⊤
  · simp [hI]
  have he : value ∘ v = value ∘ u := funext fun i =>
    (sub_eq_zero.mp ((map_sub ..).symm.trans (value_mem hI (h i)))).symm
  by_cases hf : AnalyticAt ℂ f (value ∘ u)
  · obtain ⟨_, eqn, _⟩ := op_sub_op he hf
    rw [eqn]
    exact I.sum_mem fun i _ => Ideal.mul_mem_right _ _ (h i)
  · rw [op_undefined hf, op_undefined (he.symm ▸ hf), sub_self]
    exact I.zero_mem

/-- The tangent space at the closed point. -/
abbrev Tangent (A : Type*) [CommRing A] [Algebra ℂ A] [HolRing A] :=
  (algebraMap ℂ A).Tangent value.toRingHom

theorem tangent_op (d : Tangent A) {u : ι → A} {f : (ι → ℂ) → ℂ}
    (hf : AnalyticAt ℂ f (value ∘ u)) :
    d (op f u) = fderiv ℂ f (value ∘ u) (d ∘ u) := by
  obtain ⟨w, eqn, hw⟩ := op_sub_const hf
  rw [sub_eq_iff_eq_add.mp eqn, map_add, d.base, add_zero, map_sum, hw]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [d.leibniz, map_sub, map_sub, d.base]
  simp
  exact mul_comm ..

def Hom.tangent (φ : Hom A B) : Tangent B →ₗ[ℂ] Tangent A :=
  RingHom.Tangent.push (.id ℂ) φ.toAlgHom.toRingHom
    (RingHom.ext fun _ => φ.toAlgHom.commutes _)
    (RingHom.ext φ.value_apply)

@[simp]
theorem Hom.tangent_apply (φ : Hom A B) (d : Tangent B) (a : A) :
    φ.tangent d a = d (φ a) := rfl

end OAI.NumberTheory.Transcendence.Analytic.HolRing
