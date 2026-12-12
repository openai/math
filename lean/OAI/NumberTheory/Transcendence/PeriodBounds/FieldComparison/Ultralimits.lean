module

public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
import all OAI.NumberTheory.Transcendence.TensorRate.Copy.Correlation
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import Mathlib.Topology.Metrizable.Urysohn

-- Reuse the cone extension-and-representation argument (Bail's
-- generalization of the argument originally here, skipping ~40 lines).

/-!
## Ultralimits of laws on varying spaces

Suppose each sequence of samples has a preferred "limit" in a
compact space. Can *all* observable moments pass simultaneously to
a genuine probability on that space? Yes: extend expectation using
positivity (Riesz extension and Riesz representation).

Observable here means the value at the preferred limit can be
obtained as a limit of observables on the stages. When these observables
separate, the law is also unique (in the metrizable setting here).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.Vane

open TopologicalSpace MeasureTheory Filter Topology

variable {I Y : Type*} {X : I → Type*}
variable [TopologicalSpace Y] [∀ i, TopologicalSpace (X i)]

@[expose] public section

/-- Expectation, with a notion of allowed samples (e.g. membership in support). -/
structure Stage (Z : Type*) [TopologicalSpace Z] where
  mean : C(Z,ℝ) →ₗ[ℝ] ℝ
  const (c : ℝ) : mean (ContinuousMap.const _ c) = c
  good : Set Z
  upper (f) : ∃ z ∈ good, mean f ≤ f z

def Reads (U : Ultrafilter I) (L : (∀ i, X i) → Y)
    (f : C(Y,ℝ)) (g : ∀ i, C(X i,ℝ)) : Prop :=
  ∀ x, Tendsto (fun i => g i (x i)) U (𝓝 (f (L x)))

/-- The desired transfer of all observable moments. -/
def Tracks (A : ∀ i, Stage (X i)) (U : Ultrafilter I)
    (L : (∀ i, X i) → Y) [MeasurableSpace Y] (μ : Measure Y) : Prop :=
  ∀ (f : C(Y,ℝ)) (g : ∀ i, C(X i,ℝ)), Reads U L f g →
    Tendsto (fun i => (A i).mean (g i)) U (𝓝 (∫ y, f y ∂μ))

def Separates (U : Ultrafilter I) (L : (∀ i, X i) → Y) : Prop :=
  ∀ a b, a ≠ b → ∃ (f : C(Y,ℝ)) (g : ∀ i, C(X i,ℝ)), Reads U L f g ∧ f a ≠ f b

end

variable (A : ∀ i, Stage (X i)) (U : Ultrafilter I) (L : (∀ i, X i) → Y)

/-- Cone of functions to require to have nonnegative expectation. -/
private def cone : PointedCone ℝ C(Y,ℝ) where
  carrier := {f | ∃ g : ∀ i, C(X i,ℝ), (∀ᶠ i in U, 0 ≤ (A i).mean (g i)) ∧
    ∀ x, (∀ i, x i ∈ (A i).good) →
      ∃ r ≤ f (L x), Tendsto (fun i => g i (x i)) U (𝓝 r)}
  zero_mem' := ⟨fun _ => 0, by simp, fun _ _ => ⟨0,le_rfl,tendsto_const_nhds⟩⟩
  add_mem' := by
    rintro a b ⟨g,m,r⟩ ⟨h,n,s⟩
    refine ⟨fun i => g i + h i, ?_, fun x hx => ?_⟩
    · filter_upwards [m,n] with i p q
      rw [map_add]
      exact add_nonneg p q
    · obtain ⟨_,p,t⟩ := r x hx
      obtain ⟨_,q,u⟩ := s x hx
      exact ⟨_,add_le_add p q, t.add u⟩
  smul_mem' := by
    rintro ⟨c,hc⟩ a ⟨g,m,r⟩
    refine ⟨fun i => c • g i, ?_, fun x hx => ?_⟩
    · filter_upwards [m] with i p
      rw [map_smul]
      exact mul_nonneg hc p
    · obtain ⟨_,p,t⟩ := r x hx
      exact ⟨_,mul_le_mul_of_nonneg_left p hc,t.const_mul c⟩

private lemma cone_pos {f : C(Y,ℝ)}
    (h : ∀ x, (∀ i, x i ∈ (A i).good) → 0 ≤ f (L x)) :
    f ∈ cone A U L :=
  ⟨fun _ => 0, by simp, fun x hx => ⟨0,h x hx,tendsto_const_nhds⟩⟩

private lemma cone_some {f : C(Y,ℝ)} (h : f ∈ cone A U L) :
    ∃ y, 0 ≤ f y := by
  obtain ⟨g,m,r⟩ := h
  choose x hx h using fun i => (A i).upper (g i)
  obtain ⟨_,p,t⟩ := r x hx
  exact ⟨_,le_trans (ge_of_tendsto t (m.mono fun i hi => hi.trans (h i))) p⟩

variable [CompactSpace Y]

variable [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]

omit [T2Space Y] in
private lemma int (f : C(Y,ℝ)) (μ : Measure Y) [IsFiniteMeasure μ] :
    Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Pass all observable moments to an honest law.
Support stays in any closed set containing the preferred limits
of all good samples. -/
public theorem vane {S : Set Y} (hs : IsClosed S)
    (good : ∀ x, (∀ i, x i ∈ (A i).good) → L x ∈ S) :
    ∃ μ : Measure Y, IsProbabilityMeasure μ ∧ Tracks A U L μ ∧ μ.support ⊆ S := by
  obtain ⟨μ,hμ,p⟩ := OAI.NumberTheory.Transcendence.TensorRate.Copy.represent (cone A U L)
    (fun _ h => cone_pos _ _ _ fun _ _ => h _) (fun _ => cone_some _ _ _)
  have up (f) (g) (r : Reads U L f g) (b : ℝ) (hb : ∫ y, f y ∂μ < b) :
      ∀ᶠ i in U, (A i).mean (g i) < b := by
    by_contra hn
    have m : ∀ᶠ i in U, ¬ (A i).mean (g i) < b := Ultrafilter.compl_mem_iff_notMem.mpr hn
    have h : f - ContinuousMap.const Y b ∈ cone A U L := by
      refine ⟨fun i => g i - ContinuousMap.const _ b, ?_,
        fun x _ => ⟨_,le_rfl,(r x).sub_const b⟩⟩
      filter_upwards [m] with i h
      rwa [map_sub, (A i).const, sub_nonneg, ← not_lt]
    have e := p _ h
    simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply,
      integral_sub (int f μ) (integrable_const b), integral_const,
      probReal_univ, one_smul, sub_nonneg] at e
    exact hb.not_ge e
  refine ⟨μ,hμ,?_,?_⟩
  · intro f g r
    refine tendsto_order.2 ⟨fun b hb => ?_, up f g r⟩
    simpa using up (-f) (fun i => -g i) (fun x => (r x).neg) (-b) (by simpa [integral_neg] using hb)
  · intro y hy
    by_contra hn
    obtain ⟨f,z,o,r⟩ := exists_continuous_zero_one_of_isClosed
      hs isClosed_singleton (Set.disjoint_singleton_right.mpr hn)
    have k := p (-f) (cone_pos _ _ _ fun x hx => by simp [z (good x hx)])
    rw [show (⇑(-f)) = fun y => -f y from rfl, integral_neg, neg_nonneg] at k
    have e := (integral_eq_zero_iff_of_nonneg (fun y => (r y).1) (int f μ)).mp
      (k.antisymm (integral_nonneg fun y => (r y).1))
    have h : f y = 0 := Measure.support_subset_of_isClosed
      (isClosed_eq f.continuous continuous_const) e hy
    rw [o (Set.mem_singleton y)] at h
    exact one_ne_zero h

open BoundedContinuousFunction

private def reading : StarSubalgebra ℝ (Y →ᵇ ℝ) where
  carrier := {f | ∃ g, Reads U L f.toContinuousMap g}
  algebraMap_mem' c := ⟨fun _ => ContinuousMap.const _ c, fun _ => tendsto_const_nhds⟩
  add_mem' := by
    rintro a b ⟨g,p⟩ ⟨h,q⟩
    exact ⟨g+h, fun x => (p x).add (q x)⟩
  mul_mem' := by
    rintro a b ⟨g,p⟩ ⟨h,q⟩
    exact ⟨g*h, fun x => (p x).mul (q x)⟩
  star_mem' h := h

variable {A U L}
variable [SecondCountableTopology Y]
variable {μ : Measure Y} [IsFiniteMeasure μ]

/-- When observables separate, there is only one law. -/
public lemma Tracks.uniq (t : Tracks A U L μ) (sep : Separates U L)
    {ν : Measure Y} [IsFiniteMeasure ν] (t' : Tracks A U L ν) : μ = ν := by
  let := metrizableSpaceMetric Y
  refine ext_of_forall_mem_subalgebra_integral_eq_of_polish (A := reading U L) ?_ ?_
  · intro a b n
    obtain ⟨f,g,r,h⟩ := sep a b n
    exact ⟨f, ⟨_,⟨mkOfCompact f,⟨g,r⟩,rfl⟩,rfl⟩,h⟩
  · rintro f ⟨g,r⟩
    exact tendsto_nhds_unique (t _ _ r) (t' _ _ r)

/-- Transfer invariance if action intertwines preferred limits. -/
public lemma Tracks.invariant (t : Tracks A U L μ) (sep : Separates U L)
    (T : C(Y,Y)) (R : ∀ i, C(X i,X i))
    (h : ∀ i g, (A i).mean (ContinuousMap.comp g (R i)) = (A i).mean g)
    (m : ∀ x, L (fun i => R i (x i)) = T (L x)) :
    μ.map T = μ := by
  refine (t.uniq sep ?_).symm
  intro f g r
  rw [integral_map T.continuous.measurable.aemeasurable
    f.continuous.aestronglyMeasurable]
  have s : Reads U L (f.comp T) (fun i => (g i).comp (R i)) := by
    intro x
    change Tendsto _ _ (𝓝 (f (T (L x))))
    rw [← m]
    exact r _
  simpa only [h, ContinuousMap.comp_apply] using t _ _ s

end OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.Vane
