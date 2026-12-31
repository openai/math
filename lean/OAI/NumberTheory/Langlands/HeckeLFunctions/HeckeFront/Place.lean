module

public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import OAI.NumberTheory.Langlands.FinPlace.MathlibFinite
import Mathlib.Topology.Algebra.UniformRing

/-!
# Matching completions with Mathlib
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.HeckeFront

open Langlands

open _root_.NumberField IsDedekindDomain

variable {K : Type} [Field K] [NumberField K]

open Topology

private theorem exists_axis {R L K : Type} [Ring R] [NormedField L] [CompleteSpace L]
    [NormedField K] [CompleteSpace K]
    (i : R →+* L) (f : R →+* K) (hi : DenseRange i) (hf : DenseRange f)
    {n : ℕ} (hn : 0 < n) (hp : ∀ x, ‖f x‖ = ‖i x‖ ^ n) :
    ∃ e : L ≃+* K, Continuous e ∧ (∀ x, e (i x) = f x) ∧ (∀ x, ‖e x‖ = ‖x‖ ^ n) := by
  let : PseudoMetricSpace R := .induced i inferInstance
  have hu := (show Isometry i from fun _ _ => rfl).isUniformInducing
  have hv : UniformContinuous f := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    refine ⟨min 1 ε, lt_min one_pos hε, fun {x y} h => ?_⟩
    change dist (i x) (i y) < _ at h
    rw [dist_eq_norm_sub, ← map_sub, hp, map_sub, ← dist_eq_norm_sub]
    exact lt_of_le_of_lt (pow_le_of_le_one dist_nonneg
      (le_of_lt (lt_min_iff.mp h).1) hn.ne') (lt_min_iff.mp h).2
  let F := IsDenseInducing.extendRingHom hu hi hv
  have hF : UniformContinuous F := uniformContinuous_uniformly_extend hu hi hv
  have h : ∀ x, F (i x) = f x := (hu.isDenseInducing hi).extend_eq hv.continuous
  have w x : ‖F x‖ = ‖x‖ ^ n := hi.induction_on x
    (isClosed_eq hF.continuous.norm (continuous_norm.pow n)) (fun r => by rw [h, hp])
  have t : IsUniformInducing F := by
    refine Metric.isUniformInducing_iff.mpr ⟨hF, fun δ hδ => ⟨δ ^ n, pow_pos hδ n, ?_⟩⟩
    intro x y hxy
    rw [dist_eq_norm_sub, ← map_sub, w, ← dist_eq_norm_sub] at hxy
    exact lt_of_not_ge fun hh => not_lt.mpr (pow_le_pow_left₀ hδ.le hh n) hxy
  have s : Function.Surjective F := fun y =>
    hf.induction_on y t.isComplete_range.isClosed fun x => ⟨_, h x⟩
  exact ⟨RingEquiv.ofBijective F ⟨F.injective, s⟩, hF.continuous, h, w⟩

private theorem exists_fin (v : FinPlace K) :
    ∃ e : v.Comp ≃+* v.adicCompletion K, Continuous e ∧
      (∀ x, e (algebraMap K _ x) = algebraMap K _ x) ∧
      (∀ x, ‖e x‖ = ‖x‖ ^ absDegree v.Comp) := by
  refine exists_axis _ _ v.toPlace.denseRange (v.denseRange_algebraMap K)
    (absDegree_pos _) fun x => ?_
  rw [← coe_modulus, FinPlace.coe_modulus_alg, FinitePlace.equivHeightOneSpectrum_symm_apply]
  rfl

private theorem exists_arch (v : InfinitePlace K) :
    ∃ e : v.Comp ≃+* v.Completion, Continuous e ∧
      (∀ x, e (algebraMap K _ x) = algebraMap K _ x) ∧ (∀ x, ‖e x‖ = ‖x‖ ^ 1) := by
  refine exists_axis _ _ v.toPlace.denseRange ?_ one_pos fun x => ?_
  · exact (InfinitePlace.Completion.denseRange_coe v).comp
      (WithAbs.equiv v.1).symm.surjective.denseRange (InfinitePlace.Completion.continuous_coe v)
  · rw [v.toPlace.norm_algebraMap, pow_one]
    exact InfinitePlace.Completion.norm_coe v ((WithAbs.equiv v.1).symm x)

/-- To Mathlib finite completion. -/
def fin (v : FinPlace K) : v.Comp ≃+* v.adicCompletion K := (exists_fin v).choose

/-- To Mathlib infinite completion. -/
def arch (v : InfinitePlace K) : v.Comp ≃+* v.Completion := (exists_arch v).choose

theorem continuous_arch (v : InfinitePlace K) : Continuous (arch v) :=
  (exists_arch v).choose_spec.1

theorem arch_alg (v : InfinitePlace K) (x : K) :
    arch v (algebraMap K _ x) = algebraMap K _ x := (exists_arch v).choose_spec.2.1 _

variable (v : FinPlace K)

theorem continuous_fin : Continuous (fin v) := (exists_fin v).choose_spec.1

theorem fin_alg (x : K) :
    fin v (algebraMap K _ x) = algebraMap K _ x := (exists_fin v).choose_spec.2.1 _

theorem fin_mod (x : v.Comp) : ‖fin v x‖ = modulus _ x := by
  rw [coe_modulus]
  exact (exists_fin v).choose_spec.2.2 _

theorem fin_integer {x : v.Comp} (hx : x ∈ v.toPlace.ring) :
    fin v x ∈ v.adicCompletionIntegers K := by
  suffices ‖fin v x‖ ≤ 1 from Valued.toNormedField.norm_le_one_iff.mp this
  rw [fin_mod, coe_modulus]
  exact pow_le_one₀ (norm_nonneg _) hx

end OAI.NumberTheory.Langlands.HeckeLFunctions.HeckeFront
