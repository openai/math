module

public import OAI.NumberTheory.Langlands.Jensen.PrimitiveWorks.Primitive
public import OAI.NumberTheory.Langlands.Rack.DeleteAPI.Delete
import OAI.NumberTheory.Langlands.Jensen.PrimitiveClosure
import OAI.NumberTheory.Langlands.MarkLimits
import OAI.NumberTheory.Langlands.BLine.PSHBasic
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.LMS.ConvMoment

/-!
# Removing an unused factor after evaluation

Paper 1, `realization:elimination`. In any scalar (convolution) LMS.
The hypothesis is the primitive criterion applied to all products of
the augmented family; the regularity and valuation assumptions
on that family itself, and the sample test on its tensor powers.
The conclusion allows even an arbitrary static tester, not just a
join of shifted samples. We don't need the local second moment
bound hypothesis separately.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.Jensen

open BLine Rack Filter Topology MeasureTheory

universe u v

variable {K : Type v} [NontriviallyNormedField K] [IsUltrametricDist K]
  {C : Ac.{u}} [Tensor C] [Rows C] {S : LMS C} {A B : Row C}
  {U : Set (BLine K)}

namespace Elimination

open Geometry.Langlands

/-- One generator; no other generators. -/
def one (w : K → S A) : Gens S K :=
  fun B => {x | (⟨B, x⟩ : Σ D, K → S D) = ⟨A, w⟩}

/-- `calculus:primitives` hypotheses on a family, at a fixed evaluation.
Use on open sets. -/
structure Primitive (U : Set (BLine K)) (w : K → S A) : Prop where
  const : ∀ z, pt z ∈ U → ∀ᶠ y in 𝓝 z, w y = w z
  tail : ∀ p ∈ U, ∃ c > 0, ∃ M, ∀ᶠ z in p.cn, ExpBound (displacement 0 (w z)) c M
  rank : HarmOn U (fun z => rk (w z))
  sample : ∃ i, SampleTestOn S U (one w) i

private lemma Primitive.tame {w : K → S A} (hw : Primitive U w) : TameOn U w where
  tail := hw.tail
  small z hz c _ M hM := by
    filter_upwards [hw.const z hz] with y hy
    simp [hy, displacement_self, ExpBound, hM.le]
    exact integrable_dirac (by simp)

lemma Primitive.on [IsAlgClosed K] [CompleteSpace K] {w : K → S A}
    (hw : Primitive U w) (hU : IsOpen U) (hc : S.Convolution) :
    On S U (one w) := by
  obtain ⟨_, ht⟩ := hw.sample
  let := primitiveWorks.{u, v}
  refine PrimitiveWorks.on hc hU ?_ ?_ ht
  · intro _ _ h
    cases h
    exact hw.tame
  · intro _ _ h
    cases h
    exact hw.rank

private lemma centered (hc : S.Convolution) {x : S A}
    (hm : ∫ t, t ∂(displacement 0 x) = (0 : ℝ)) : S.Centered x := by
  have : IsProbabilityMeasure (displacement 0 x) := by
    rw [isProbabilityMeasure_iff_real, displacement_univ, S.mass]
  have h := hc 0 x 0 x
  rw [S.mul_zero_zero] at h
  unfold LMS.Centered
  rw [dist_comm, dist_comm x, BTMetric.dist_eq_d₂, BTMetric.dist_eq_d₂,
    ← integral_sq_displacement, ← integral_sq_displacement, h,
    LMS.ConvMoment.second (memLp_displacement ..) (memLp_displacement ..), hm]
  ring

end Elimination

/-- **Elimination after evaluation** (Paper 1 `realization:elimination`).
Infrastructure hypothesis `DeleteAPI`: see `Rack.DeleteClosure`. -/
theorem elimination [DeleteAPI.{u, v}] [IsAlgClosed K] [CompleteSpace K]
    (hc : S.Convolution) (hU : IsOpen U) {x : K → S A} {y : K → S B}
    (h : Elimination.Primitive U (fun z => S.mul (x z) (y z)))
    (hm : ∀ z, pt z ∈ U → ∫ t, t ∂(displacement 0 (y z)) = (0 : ℝ))
    {V : Set (BLine K)} (hs : V ⊆ U) {g : K → ℝ} (hg : HarmOn V g) (G : S A) :
    BoundPSH V (fun z => gap (shift (x z) (g z)) G) := by
  have hop := h.on hU hc
  have hx := (hop.markOn (x := fun z => S.mul (x z) (y z)) rfl).delete hU
    (fun z hz => Elimination.centered hc (hm z hz))
  exact WPSHOn.boundPSH fun p hp =>
    (hop.markedOn hU).test (hs hp) (.shift (hg p hp) (.var hx)) G

/-- For the germ-local primitive sample test, one may test with
harmonic shifts on arbitrary subopens with samples in that subopen. -/
lemma SampleTestOn.of_subopens [IsAlgClosed K] (hU : IsOpen U)
    {g : Gens S K} {i : Side}
    (h : ∀ {V}, IsOpen V → V ⊆ U →
      ∀ {A} {w : K → S A}, Word S g w →
      ∀ {a}, Anchor (pt ⁻¹' V) i w a →
      ∀ {f}, HarmOn V f → WPSHOn V (fun z => i.gap (shift (w z) (f z)) a)) :
    SampleTestOn S U g i := by
  classical
  intro A w hw a ha p hp f hf
  let f' (N : Set (BLine K)) (z : K) := if pt z ∈ N then f z else 0
  have eq {N} (hN : N ∈ 𝓝 p) : f =ᶠ[p.cn] f' N :=
    mem_of_superset (tendsto_pt_cn p hN) fun _ hz => (ite_eq_left hz).symm
  let V N := U ∩ {q | HarmAt q (f' N)}
  obtain ⟨N, hN, sub⟩ : ∃ R ∈ 𝓝 p, ∀ N ∈ 𝓝 p, N ⊆ R → Anchor (pt ⁻¹' V N) i w a := by
    induction ha with
    | @sample z hz t =>
      by_cases e : p = pt z
      · subst p
        refine ⟨_, univ_mem, ?_⟩
        intro _ hn _
        apply Anchor.sample
        exact ⟨hz, hf.congr (eq hn)⟩
      obtain ⟨R, W, r, u, pr, zw, d⟩ := t2_separation e
      refine ⟨R, r.mem_nhds pr, ?_⟩
      intro N _ nr
      apply Anchor.sample
      refine ⟨hz, (harmAt_const 0).congr ?_⟩
      filter_upwards [tendsto_pt_cn _ (u.mem_nhds zw)] with z hz
      have n : pt z ∉ N := fun h => Set.disjoint_left.mp d (nr h) hz
      exact (ite_eq_right n).symm
    | bound _ _ p₁ p₂ =>
      obtain ⟨_, hr, hs⟩ := p₁
      obtain ⟨_, hr', hs'⟩ := p₂
      exact ⟨_, inter_mem hr hr', fun _ hn nr =>
        .bound (hs _ hn (nr.trans Set.inter_subset_left))
          (hs' _ hn (nr.trans Set.inter_subset_right))⟩
  have hv : IsOpen (V N) := hU.inter (isOpen_iff_mem_nhds.mpr fun _ h => HarmAt.eventually h)
  refine (h hv Set.inter_subset_left hw (sub _ hN Set.Subset.rfl)
    (f := f' N) (fun _ h => h.2) p ⟨hp, hf.congr (eq hN)⟩).congr ?_
  filter_upwards [(eq hN).symm] with z hz using by rw [hz]

end OAI.NumberTheory.Langlands.Jensen
