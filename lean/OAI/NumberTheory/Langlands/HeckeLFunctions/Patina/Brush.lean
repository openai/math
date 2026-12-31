module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Patina.Mingle
public import OAI.NumberTheory.Langlands.CylExtend
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering.Reference
public import OAI.NumberTheory.Langlands.Harmonic.Criterion

/-!
# Approximation by short nonnegative cylindrically smooth comparisons
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Patina

open TimeGroup CompactlySupported Filter Topology InnerProductSpace _root_.MeasureTheory
open scoped PTensor

attribute [local instance low] InnerProductSpace.complexToReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (H : Harmonic G)

local notation "Fib" => H ⊗π[ℝ] H
local notation "Z" => TimeGroup G
local notation "F" z:max => (ContinuousLinearMap.restrictScalars ℝ (H.pull z))
local notation "π" => crossProj H.quat

local notation "Test" => C_c(Z, ℝ)
variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

open FundamentalCurve.Pairing.Metering

variable [T2Space G]

private lemma dab (U : Set Z) (h : U ∈ 𝓝 (1:Z)) :
    ∃ d : Test, tsupport d ⊆ U ∧ 0 ≤ d ∧ CylTest d ∧ ∫ z, d z ∂kappa G = 1 := by
  rw [← nhdsSet_singleton] at h
  obtain ⟨f,t,sub,ic,one⟩ := exists_cylTest_bump isCompact_singleton h
  rw [nhdsSet_singleton] at one
  let m := ∫ z, f z ∂kappa G
  have pos : 0 < m := integral_pos_of_integrable_nonneg_nonzero
    t.continuous (t.continuous.integrable_of_hasCompactSupport t.hasCompactSupport)
    (fun z => (ic z).1) (one.eq_of_nhds.trans_ne one_ne_zero)
  have s := t.const_smul m⁻¹
  refine ⟨⟨⟨_,s.continuous⟩,s.hasCompactSupport⟩,?_,?_,s,?_⟩
  · refine (closure_mono ?_).trans sub
    exact fun _ hz e => hz (by simp [e])
  · exact fun z => mul_nonneg (inv_nonneg.2 pos.le) (ic z).1
  · change ∫ z, m⁻¹ * f z ∂kappa G = 1
    rw [integral_const_mul]
    exact inv_mul_cancel₀ pos.ne'

variable {H}

omit [T2Space G] in
private lemma shade (c : H.TensorCriterion) (d : Test)
    (h : Schatten.IsTraceClass (graphOpR H d)) : ∃ s, Hit H s d := by
  let P : Permission Z := .pair _ isOpen_univ
  let p : PairIdx P.n := PairIdx.two
  obtain ⟨t,ht⟩ := (c.matching_graph (Y := Z) 0 P p ⟨d, Set.subset_univ _⟩).mpr h
  replace ht := congr($(ht).2 p)
  rw [wtT_snd,wtP_snd] at ht
  exact ⟨Tens.cross p.i p.j t,by simpa [Hit] using ht⟩

/-- On a compact, matching tensors with Brief profile approximate all matched
pairs, provided smooth moments are trace-class and the tensor criterion holds.
(Profile for the target pair supported in the interior.) -/
lemma tenebrous
    (c : H.TensorCriterion)
    (h : ∀ d : Test, CylSmooth d → Schatten.IsTraceClass (graphOpR H d))
    (b : Test) (t : Fib) (hit : Hit H t b)
    {l : ℝ} (pos : 0 < l) (K : Set Z) [CompactSpace K]
    (sub : tsupport b ⊆ interior K)
    (L : Submodule ℝ (Fib × C(K, ℝ)))
    (yes : ∀ d : Test, tsupport d ⊆ K → Brief l d →
      ∀ s, Hit H s d → (s, see K d) ∈ L) :
    (t, see K b) ∈ L.topologicalClosure := by
  obtain ⟨u,v,hu,-,h1,hb,short⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (1:Z))) b.hasCompactSupport
    (isOpen_interior (s := K) |>.preimage continuous_mul)
    (by rintro ⟨z,y⟩ ⟨(rfl : z = 1),hy⟩; simpa using sub hy)
  refine mingle hit _ L.isClosed_topologicalClosure ?_ ?_
  · intro t ht
    apply L.le_topologicalClosure
    rw [← (see K).map_zero]
    exact yes 0 (by simp) ⟨le_rfl,cylSmooth_const 0,⟨0,by simp⟩⟩ _ (by simp [Hit,ht])
  · intro U hU
    let I := Set.Ioo (-l/2) (l/2)
    let f (z : Z) := z.1.toAdd
    have seed : U ∩ u ∩ f ⁻¹' I ∈ 𝓝 (1:Z) := by
      refine inter_mem (inter_mem hU (hu.mem_nhds (h1 rfl))) ?_
      exact (by fun_prop : Continuous f).continuousAt
        (Ioo_mem_nhds (by change _ < 0; linarith) (by change 0 < _; linarith))
    obtain ⟨d,sd,d0,test,int⟩ := dab _ seed
    obtain ⟨s,good⟩ := shade c d (h d test.cylSmooth)
    refine ⟨d,s,d0,fun _ hz => (sd hz).1.1,int,good,fun y hy => ?_⟩
    have t := test.comp_mul_right y⁻¹
    let r : Test := ⟨⟨_,t.continuous⟩,t.hasCompactSupport⟩
    have pull (w : Z) (hw : w ∈ tsupport r) : w * y⁻¹ ∈ tsupport d :=
      tsupport_comp_subset_preimage d (continuous_mul_const y⁻¹) hw
    apply L.le_topologicalClosure
    refine yes r ?_ ⟨fun x => d0 (x * y⁻¹), t.cylSmooth, f y - l/2, ?_⟩ _
      (hit_east good y (by intro; rfl))
    · intro w hw
      have : (w * y⁻¹) * y ∈ interior K :=
        @short (w * y⁻¹, y) ⟨(sd (pull _ hw)).1.2,hb hy⟩
      simpa using interior_subset this
    · intro w hw
      have hw' := (sd (pull _ hw)).2
      simp [I, f] at hw' ⊢
      constructor <;> linarith

end OAI.NumberTheory.Langlands.HeckeLFunctions.Patina
