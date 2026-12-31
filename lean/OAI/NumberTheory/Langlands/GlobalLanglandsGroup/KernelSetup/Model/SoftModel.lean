module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.KernelSetup.Extreme
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Source.SourceAlgebra
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Convex.Integral

/-!
# From algebra representations to group representations

In a Hilbert model of our operator algebra, one automatically has a
continuous unitary representation on the closed span of ranges of
soft operators. We will arrange that this fills the model.
-/

@[expose] public section

open MeasureTheory Submodule

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.KernelSetup.Model

variable {G V ι : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [AddCommGroup V] [Module ℂ V]
    {P : Source G} {S : KernelSetup P.A V ι} (M : S.Model)

/-- The representation map is continuous. -/
def repL : P.A →L[ℂ] (M.H →L[ℂ] M.H) :=
  M.rep.toLinearMap.mkContinuous 1 (fun a => by rw [one_mul]; exact M.contract a)

lemma continuous_rep_apply (x : M.H) : Continuous fun a => M.rep a x :=
  M.repL.continuous.clm_apply continuous_const

variable [BorelSpace G] [SecondCountableTopology G]

/-- Closed span of ranges of soft operators. -/
def part : Submodule ℂ M.H :=
  (span ℂ {x | ∃ a y, P.Soft a ∧ M.rep a y = x}).topologicalClosure

lemma part_closed : IsClosed (M.part : Set M.H) := isClosed_topologicalClosure _

lemma mem_part {a : P.A} (ha : P.Soft a) (x : M.H) : M.rep a x ∈ M.part :=
  le_topologicalClosure _ (subset_span ⟨a, x, ha, rfl⟩)

lemma part_induct {p : M.H → Prop} (h : ∀ a, P.Soft a → ∀ x, p (M.rep a x))
    (zero : p 0) (add : ∀ x y, p x → p y → p (x + y))
    (smul : ∀ (z : ℂ) x, p x → p (z • x)) (closed : IsClosed {x | p x}) :
    ∀ x ∈ M.part, p x := by
  let U : Submodule ℂ M.H :=
    { carrier := {x | p x}
      zero_mem' := zero
      add_mem' := add _ _
      smul_mem' := fun z _ => smul z _ }
  change M.part ≤ U
  refine topologicalClosure_minimal _ (span_le.mpr ?_) closed
  rintro _ ⟨a, x, ha, rfl⟩
  exact h a ha x

lemma norm_orbit (g : G) (x : M.H) : ‖M.rep (P.orbit g) x‖ = ‖x‖ := by
  have le (g : G) (x : M.H) : ‖M.rep (P.orbit g) x‖ ≤ ‖x‖ :=
    (M.norm_rep_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (P.norm_orbit g))
  refine le_antisymm (le _ _) ?_
  simpa only [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel,
    map_one, one_apply_eq_self] using le g⁻¹ (M.rep (P.orbit g) x)

lemma cont_orbit :
    ∀ x ∈ M.part, Continuous fun g => M.rep (P.orbit g) x := by
  refine M.part_induct ?_ ?_ ?_ ?_ ?_
  · intro a ha x
    simp only [← mul_apply_eq_comp, ← map_mul]
    exact (M.continuous_rep_apply x).comp ha
  · simp only [map_zero]
    exact continuous_const
  · intro x y hx hy
    simp only [map_add]
    exact hx.add hy
  · intro z x hx
    simp only [map_smul]
    exact continuous_const.smul hx
  · refine isSeqClosed_iff_isClosed.mp (fun {u x} hu ht => ?_)
    refine TendstoUniformly.continuous (p := Filter.atTop)
      (F := fun n g => M.rep (P.orbit g) (u n)) ?_
      (Filter.Eventually.of_forall hu).frequently
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    refine (Metric.tendsto_nhds.mp ht ε hε).mono (fun n hn g => ?_)
    rwa [dist_comm, dist_eq_norm, ← map_sub, M.norm_orbit, ← dist_eq_norm]

lemma soft_mean (μ : ProbabilityMeasure G) {a : P.A} (ha : P.Soft a) (x : M.H) :
    M.rep (P.meanA μ) (M.rep a x) = ∫ g, M.rep (P.orbit g * a) x ∂μ := by
  rw [← mul_apply_eq_comp, ← map_mul, ha.mean_mul μ]
  exact (((ContinuousLinearMap.apply ℂ M.H x).comp M.repL).integral_comp_comm
    (ha.integrable μ)).symm

/-- Model as a unitary representation, provided the soft part is everything. -/
abbrev asSource (h : M.part = ⊤) : Source G where
  π :=
    { V := M.H
      ρ := M.rep.toMonoidHom.comp P.orbit
      continuous_ρ x := M.cont_orbit x (h ▸ mem_top) }
  unitary := M.norm_orbit

lemma rep_mean (h : M.part = ⊤) (μ : ProbabilityMeasure G) :
    M.rep (P.meanA μ) = (M.asSource h).mean μ := by
  suffices h' : ∀ x ∈ M.part, M.rep (P.meanA μ) x = (M.asSource h).mean μ x from
    ContinuousLinearMap.ext fun x => h' x (h ▸ mem_top)
  refine M.part_induct ?_ ?_ ?_ ?_
    (isClosed_eq (M.rep _).continuous ((M.asSource h).mean μ).continuous)
  · intro a ha x
    rw [M.soft_mean μ ha, Source.mean_apply]
    simp only [map_mul, mul_apply_eq_comp]
    rfl
  · rw [map_zero, map_zero]
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]
  · intro z x hx
    rw [map_smul, map_smul, hx]

variable [IsTopologicalGroup G]

lemma stable_induct (U : Submodule ℂ M.H) (hc : IsClosed (U : Set M.H))
    (h : ∀ μ, ∀ x ∈ U, M.rep (P.meanA μ) x ∈ U) :
    ∀ a, ∀ x ∈ U, M.rep a x ∈ U := by
  refine P.induct h ?_ ?_ ?_ ?_
  · intro z x hx
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
    exact U.smul_mem z hx
  · intro a b ha hb x hx
    rw [map_add]
    exact U.add_mem (ha x hx) (hb x hx)
  · intro a b ha hb x hx
    rw [map_mul]
    exact ha _ (hb x hx)
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      hc.preimage (M.continuous_rep_apply x)

lemma part_stable : ∀ a, ∀ x ∈ M.part, M.rep a x ∈ M.part := by
  refine M.stable_induct _ M.part_closed (fun μ => ?_)
  refine M.part_induct ?_ ?_ ?_ ?_ (M.part_closed.preimage (M.rep _).continuous)
  · intro a ha x
    rw [M.soft_mean μ ha]
    refine (M.part.restrictScalars ℝ).convex.integral_mem M.part_closed
      (.of_forall fun g => M.mem_part (ha.left g) x) ?_
    exact ((ContinuousLinearMap.apply ℂ M.H x).comp M.repL).integrable_comp
      (ha.integrable μ)
  · rw [map_zero]
    exact zero_mem _
  · intro x y hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro z x hx
    rw [map_smul]
    exact M.part.smul_mem z hx

lemma irred {B : ℝ} (h : M.part = ⊤) [Nontrivial M.H]
    (hd : DenseRange M.asVec)
    (he : M.kernel ∈ (S.kernels B).extremePoints ℝ) :
    (M.asSource h).π.Irred := by
  refine ⟨inferInstanceAs (Nontrivial M.H), fun U hc st => ?_⟩
  refine M.irreducible_of_extreme hd he U hc (M.stable_induct U hc ?_)
  intro μ x hx
  rw [M.rep_mean h μ, Source.mean_apply]
  exact (U.restrictScalars ℝ).convex.integral_mem hc
    (.of_forall fun g => st g hx) ((M.asSource h).integrable_orbit μ x)

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.KernelSetup.Model
