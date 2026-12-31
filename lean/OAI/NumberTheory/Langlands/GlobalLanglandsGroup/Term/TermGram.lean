module

import OAI.NumberTheory.Langlands.FastGL

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term.TermTest
public import OAI.NumberTheory.Langlands.HilbRepTensor
import OAI.NumberTheory.Langlands.TensorRep
import OAI.NumberTheory.Langlands.TensorTotal
import OAI.Analysis.Langlands.HilbRepGram
import OAI.Analysis.Langlands.TotalSets
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Projection to a Hilbert tensor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term

open Filter _root_.MeasureTheory MGL Topology Function
open scoped ComplexConjugate InnerProductSpace

variable {F : Type} [Field F] [NumberField F]
  {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
  {f g : (∀ i, MGL (d i) (Adele F)) → ℂ}

local notation "B" i:max => MGL (d i) (Adele F)
local notation "μ" => Measure.pi (fun i => autoMeasure (d i) F)


section

variable {X A : Type} [MeasurableSpace X] {η : Measure X}

lemma inner_toLp {f g : X → ℂ} (hf : MemLp f 2 η) (hg : MemLp g 2 η) :
    ⟪hf.toLp f, hg.toLp g⟫_ℂ = ∫ x, conj (f x) * g x ∂η := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hx'
  rw [hx, hx', RCLike.inner_apply', mul_comm]

variable [AddCommGroup A] [Module ℂ A]

def liftL2 (f : A →ₗ[ℂ] (X → ℂ)) (h : ∀ a, MemLp (f a) 2 η) :
    A →ₗ[ℂ] Lp ℂ 2 η where
  toFun a := (h a).toLp (f a)
  map_add' a b := by rw [← MemLp.toLp_add]; simp
  map_smul' c a := by rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; simp

lemma continuous_liftL2 [TopologicalSpace A] [IsTopologicalAddGroup A]
    [FirstCountableTopology A] [IsFiniteMeasure η]
    (f : A →ₗ[ℂ] (X → ℂ)) (h : ∀ a, MemLp (f a) 2 η)
    (hc : ∀ x, Continuous (fun a => f a x))
    (hb : ∀ S : Set A, IsCompact S → ∃ C, 0 < C ∧ ∀ a ∈ S, ∀ x, ‖f a x‖ ≤ C) :
    Continuous (liftL2 f h) := by
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero]
  apply tendsto_of_seq_tendsto
  intro a ha
  obtain ⟨C, hC, b⟩ := hb _ ha.isCompact_insert_range
  have ht : Tendsto (fun n => ⟪liftL2 f h (a n), liftL2 f h (a n)⟫_ℂ) atTop (𝓝 0) := by
    simp only [liftL2, LinearMap.coe_mk, AddHom.coe_mk, inner_toLp]
    rw [show (0 : ℂ) = ∫ _ : X, (0 : ℂ) ∂η by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ => C*C) (fun n => ?_)
      (integrable_const _) (fun n => .of_forall fun x => ?_) (.of_forall fun x => ?_)
    · have m := (h (a n)).aestronglyMeasurable
      exact (Complex.continuous_conj.comp_aestronglyMeasurable m).mul m
    · rw [norm_mul, RCLike.norm_conj]
      have he := b _ (Set.mem_insert_of_mem _ (Set.mem_range_self n)) x
      gcongr
    · have t : Tendsto (fun n => f (a n) x) atTop (𝓝 0) := by
        simpa [comp_def] using (hc x).continuousAt.tendsto.comp ha
      simpa [comp_def] using (Complex.continuous_conj.continuousAt.tendsto.comp t).mul t
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa using ht.norm.sqrt

end

namespace Test

open Analysis.Langlands

open HilbRep

variable (t : ∀ i, Test F (d i))

abbrev space := tensor (fun i => (t i).rep)

def vec (v : ∀ i, (t i).rep.ASmooth) : space t :=
  tensorPure (fun i => (t i).rep) (fun i => (t i).rep.aVal (v i))

omit [DecidableEq ι] in
lemma vec_dense [HaveAutoApprox] :
    Dense (Submodule.span ℂ (Set.range (vec t)) : Set (space t)) :=
  HilbTensor.dense_pure_of_total (fun i => (t i).rep.aVal)
    fun i => (t i).rep.denseRange_aVal.mono Submodule.subset_span

omit [DecidableEq ι] in
lemma vec_act (a v) : (space t).ρ a (vec t v) =
    vec t (fun i => (t i).rep.aρ (a i) (v i)) := by
  simp only [vec, aVal_aρ]
  exact ρ_tensorPure ..

def IsProjector (P : Lp ℂ 2 μ →L[ℂ] space t) : Prop :=
  ∀ f (hf : MemLp f 2 μ) v, ⟪vec t v, P (hf.toLp f)⟫_ℂ = ∫ x, conj (pure t v x) * f x ∂μ

variable [HasFiniteVolume] [CuspDecay] [∀ i, NeZero (d i)] [HaveAutoApprox]

open scoped FastGL in
lemma exists_projector : ∃ P, IsProjector t P := by
  have h v : MemLp (pure t v) 2 μ := nice_memLp (good t v).toNice
  obtain ⟨T, hT⟩ := extend_gram (vec t) (fun v => (h v).toLp _) (vec_dense t)
    (fun v w => calc
      _ = ∏ i, ∫ x, conj ((t i).r.form (v i) x) * (t i).r.form (w i) x ∂autoMeasure (d i) F :=
        (inner_tensorPure ..).trans (Finset.prod_congr rfl fun i _ => (t i).r.inner ..)
      _ = _ := by
        rw [inner_toLp, ← integral_fintype_prod_eq_prod]
        simp [pure, Finset.prod_mul_distrib])
  refine ⟨T.toContinuousLinearMap.adjoint, fun f hf v => ?_⟩
  rw [ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap,
    hT, inner_toLp]

variable {t} {P : Lp ℂ 2 (Measure.pi (fun i => autoMeasure (d i) F)) →L[ℂ] space t}

lemma IsProjector.equiv (hP : IsProjector t P) (hf : Good f)
    (hf' : MemLp f 2 μ) (hg' : MemLp g 2 μ) (a) (z : ℂ)
    (he : ∀ x, g x = z * f (x*a)) :
    P (hg'.toLp g) = z • (space t).ρ a (P (hf'.toLp f)) := by
  have hu : (space t).Unitary := unitary_tensor _ fun i => (t i).unitary
  refine ext_inner_of_total_left _ (vec_dense t) fun v => ?_
  let w i := (t i).rep.aρ ((a⁻¹) i) (v i)
  rw [inner_smul_right, hu.inner_right, vec_act, hP, hP, ← ((good t w).pair hf).right a,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have e : pure t w (x*a) = pure t v x := by
    simpa [w] using (pure_mul t v (x*a) a⁻¹).symm
  dsimp only
  rw [e, he, mul_left_comm]

end Test

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term
