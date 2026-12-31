module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Output
public import OAI.NumberTheory.Langlands.SU2.Matrix
import OAI.NumberTheory.Langlands.PoissonPush
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Reading the finite contact law

Surjectivity encodes the three possible groups. This file unpacks
the possibilities, and verifies density side conditions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Read

open Set _root_.MeasureTheory Topology SU2
open scoped Pointwise

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable {G : Type} [Group G] [TopologicalSpace G] [T2Space G]
variable {q : D →ₜ* G} {σ : SU2 →ₜ* G}

private lemma null_pole (h : SliceLaw σ q) (hne : ¬Subsingleton G) :
    vol {x | q x = 1} = 0 := by
  by_contra hpos
  have m : MeasurableSet (q.ker : Set D) :=
    (isClosed_eq q.continuous continuous_const).measurableSet
  have op : IsOpen (q.ker : Set D) := q.ker.isOpen_of_mem_nhds (g := 1) <|
    Filter.mem_of_superset (vol.div_mem_nhds_one_of_haar_pos _ m (pos_iff_ne_zero.mpr hpos)) (by
      rintro _ ⟨x,hx,y,hy,rfl⟩
      exact q.ker.div_mem hx hy)
  let r (x : kerTime D) := q x
  have c : Continuous r := q.continuous.comp continuous_subtype_val
  have u : Function.Surjective r := fun g =>
    let ⟨x,hx,e⟩ := h.surj_q g; ⟨⟨x,hx⟩,e⟩
  have oc : IsOpen ({1} : Set G) :=
    (c.isClosedMap.isQuotientMap c u).isOpen_preimage.mp (op.preimage continuous_subtype_val)
  have cl : IsClopen (σ ⁻¹' {1}) :=
    ⟨isClosed_singleton.preimage σ.continuous,oc.preimage σ.continuous⟩
  have triv (x : G) : x = 1 := by
    obtain ⟨y,rfl⟩ := h.surj_sigma x
    change y ∈ σ ⁻¹' {1}
    rw [cl.eq_univ ⟨1,map_one _⟩]
    trivial
  exact hne ⟨fun x y => (triv x).trans (triv y).symm⟩

/-- Determinant convention (also for the orbit law). -/
theorem determinant (u : SU2) (r : ℝ) (hr : r ∈ Icc 0 1) :
    ((poisson r u : ℝ) : ℂ) = (Matrix.det (1 - (r:ℂ) • mat u))⁻¹ ∧
    (Matrix.det (1 - (r:ℂ) • mat u) = 0 → r = 1 ∧ u = 1) := by
  have e : Matrix.det (1 - (r:ℂ) • mat u) = ((1 - 2*r*u.re + r^2 : ℝ) : ℂ) := by
    push_cast
    have e₁ := det_mat u
    have e₂ := trace_mat u
    rw [Matrix.trace_fin_two] at e₂
    rw [Matrix.det_fin_two] at *
    simp
    linear_combination (r:ℂ)^2 * e₁ - (r:ℂ) * e₂
  rw [e,poisson,Complex.ofReal_inv]
  refine ⟨rfl, fun h => ?_⟩
  norm_cast at h
  have : r = 1 := by nlinarith [hr.1,u.re_le]
  exact ⟨this,(re_eq_one u).mp (by rw [this] at h; linarith)⟩

/-- How to read `FiniteLaw`.
The three cases specify exactly the three topological groups, via quotient
maps with indicated fibers. The formula in the adjoint case works with
either lift. The zero-denominator issue at radius one in the nontrivial
cases occurs only on a volume-null set. -/
theorem finite_cases (h : SliceLaw σ q) :
    IsQuotientMap σ ∧
    (∀ r, Measurable (fun a => poissonPush σ r (q a))) ∧
    (∀ r, 0 ≤ r → ∀ g, 0 ≤ poissonPush σ r g) ∧
    ((Subsingleton G ∧ (∀ r g, poissonPush σ r g = 1) ∧
      vol.restrict {a | time a = 0 ∧ a ≠ 1} ≤ lam (D := D)) ∨
    (vol {x | q x = 1} = 0 ∧
      ((Function.Injective σ ∧ ∀ r u, poissonPush σ r (σ u) = poisson r u) ∨
       ((∀ u v, σ u = σ v ↔ u = v ∨ u = -v) ∧
         ∀ r u, poissonPush σ r (σ u) = (poisson r u + poisson r (-u))/2)))) := by
  borelize G
  refine ⟨σ.continuous.isClosedMap.isQuotientMap σ.continuous h.surj_sigma, fun r =>
    (measurable_poissonPush h.surj_sigma r).comp q.continuous.measurable,
    fun _ hr => poissonPush_nonneg σ hr, ?_⟩
  by_cases he : Subsingleton G
  · left
    have e r g : poissonPush σ r g = 1 := by simp [poissonPush,he]
    refine ⟨he,e,?_⟩
    change vol.restrict ({g : D | time g = 0} ∩ {1}ᶜ) ≤ lam
    simpa [baseSlice,e,Measure.restrict_restrict (measurableSet_singleton _).compl,inter_comm]
      using h.lower
  right
  refine ⟨null_pole h he,?_⟩
  have lift u : σ (Function.invFun σ (σ u)) = σ u :=
    Function.rightInverse_invFun h.surj_sigma _
  by_cases hi : Function.Injective σ
  · exact Or.inl ⟨hi,fun r u => by simp [poissonPush,he,hi,hi (lift u)]⟩
  right
  have fiber u v : σ u = σ v ↔ u = v ∨ u = -v := by
    rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
    change u * v⁻¹ ∈ σ.ker ↔ _
    rw [ker_of_noninj h.surj_sigma he hi, SU2.mem_center_iff]
    simp_rw [mul_inv_eq_iff_eq_mul,neg_mul,one_mul]
  refine ⟨fiber, fun r u => ?_⟩
  simp only [poissonPush,ite_eq_right he,ite_eq_right hi]
  rcases (fiber ..).mp (lift u) with e | e
  · rw [e]
  · rw [e,neg_neg,add_comm]

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Read
