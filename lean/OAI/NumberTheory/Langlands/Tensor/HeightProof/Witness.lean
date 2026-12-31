module

public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Value
public import OAI.NumberTheory.Langlands.Tensor.MinimalAPI
public import OAI.NumberTheory.Langlands.Tensor.TopologyCompact

public import Mathlib.Algebra.Order.BigOperators.Expect

/-! Finite witness by minimality, and an averaged version. -/

public section

namespace OAI.NumberTheory.Langlands.Tensor.HeightProof

open _root_.NumberField
open scoped Classical

open Filter Topology
open scoped BigOperators

variable {X K : Type} [Field K] {H : Price X K}

theorem tendsto_value {ι : Type*} {p : ι → Price X K}
    {l : Filter ι} (ht : Tendsto p l (𝓝 H)) (law : H.Law .trivial)
    (hp : ∀ i, (p i).Law .trivial) (t) :
    Tendsto (fun i => value (p i) t) l (𝓝 (value H t)) := by
  unfold value
  by_cases hz : t = 0
  · simp only [law.bot.mpr hz,fun i => (hp i).bot.mpr hz]
    exact tendsto_const_nhds
  · exact (continuousAt_unbotD 0 (mt law.bot.mp hz)).tendsto.comp
      (tendsto_pi_nhds.mp ht t)

variable [PseudoMetricSpace X] {R : Comparisons K}

private theorem limit {ι : Type*} {p : ι → Price X K} {u : Ultrafilter ι}
    (min : H.ModularMinimal R) (hp : ∀ i, (p i).Law .trivial)
    (hr : ∀ i, (p i).Respects R)
    {d : ι → ℝ} (hd : Tendsto d u (𝓝 0))
    (high : ∀ t, ∀ᶠ i in (u : Filter ι), value (p i) t ≤ value H t + d i)
    (gap : ∀ x y, ∀ᶠ i in (u : Filter ι), |(p i).gap .trivial x y - dist x y| ≤ d i) :
    Tendsto p u (𝓝 H) := by
  have h (t) : ∃ c, Tendsto (fun i => p i t) u (𝓝 c) := by
    have ev : ∀ᶠ i in (u : Filter ι), p i t ∈ Set.Icc ⊥ (↑(value H t + 1)) := by
      filter_upwards [high t,hd.eventually_le_const zero_lt_one] with i hi di
      exact ⟨bot_le,(price_le ..).trans (WithBot.coe_le_coe.mpr (by linarith))⟩
    obtain ⟨c,_,hc⟩ := isCompact_iff_ultrafilter_le_nhds.mp isCompact_Icc
      (u.map (fun i => p i t)) (le_principal_iff.mpr ev)
    exact ⟨c,hc⟩
  choose q ht using h
  change Price X K at q
  have t : Tendsto p u (𝓝 q) := tendsto_pi_nhds.mpr ht
  have k := Price.Law.limit t (Eventually.of_forall hp)
  have : q = H := by
    refine min.minimal ⟨k,fun x y => ?_⟩ ?_ ?_
    · have e := le_of_tendsto_of_tendsto
        ((Price.tendsto_gap t k.toWeakLaw x y).sub_const (dist x y)).abs hd (gap x y)
      exact sub_eq_zero.mp (abs_nonpos_iff.mp e)
    · intro _ _ _ f a b hab
      rw [Price.along_test,Price.along_test]
      exact le_of_tendsto_of_tendsto (ht _) (ht _)
        (Eventually.of_forall fun i => by simpa only [Price.along_test] using hr i f hab)
    · intro a
      by_cases ha : a = 0
      · rw [k.bot.mpr ha]; exact bot_le
      rw [price_eq k ha,price_eq min.toLaw ha,WithBot.coe_le_coe]
      simpa using le_of_tendsto_of_tendsto (tendsto_value t k hp a)
        (hd.const_add (value H a)) (high a)
  rwa [← this]


private theorem net (A : Type) (B : Type) :
    ∃ (I : Type) (u : Ultrafilter I) (s : I → Finset A) (r : I → Finset B) (d : I → ℝ),
      (∀ i, 0 < d i) ∧ Tendsto d u (𝓝 0) ∧
      (∀ a, ∀ᶠ i in (u : Filter I), a ∈ s i) ∧
      (∀ b, ∀ᶠ i in (u : Filter I), b ∈ r i) := by
  let I := Finset A × Finset B × ℕ
  let u := Ultrafilter.of (atTop (α := I))
  have bound (i0 : I) : ∀ᶠ i in (u : Filter I), i0 ≤ i :=
    (eventually_ge_atTop i0).filter_mono (Ultrafilter.of_le _)
  have t : Tendsto (fun i : I => i.2.2) u atTop := tendsto_atTop.2
    fun n => (bound (∅,∅,n)).mono fun _ hi => hi.2.2
  exact ⟨I,u,(·.1),(·.2.1),fun i => 1 / ((i.2.2:ℝ) + 1),fun i => by positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat.comp t,
    fun a => (bound ({a},∅,0)).mono fun _ hi => hi.1 (Finset.mem_singleton_self _),
    fun b => (bound (∅,{b},0)).mono fun _ hi => hi.2.1 (Finset.mem_singleton_self _)⟩

private theorem witness_one (min : H.ModularMinimal R) (T) {ε : ℝ} (he : 0 < ε) :
    ∃ (tests : Finset (Test X K)) (pairs : Finset (X × X)) (d : ℝ), 0 < d ∧
      ∀ q : Price X K, q.Law .trivial → q.Respects R →
        (∀ t ∈ tests, value q t ≤ value H t + d) →
        (∀ a ∈ pairs, |q.gap .trivial a.1 a.2 - dist a.1 a.2| ≤ d) →
        value H T ≤ value q T + ε := by
  by_contra! bad
  obtain ⟨I,u,s,r,d,pos,hd,hs,hr⟩ := net (Test X K) (X × X)
  choose p k using fun i => bad (s i) (r i) (d i) (pos i)
  have hp := fun i => (k i).1
  have t := limit min hp (fun i => (k i).2.1) hd
    (fun a => (hs a).mono fun i => (k i).2.2.1 a)
    (fun x y => (hr _).mono fun i => (k i).2.2.2.1 (x,y))
  have le := le_of_tendsto_of_tendsto' ((tendsto_value t min.toLaw hp T).add_const ε)
    tendsto_const_nhds (fun i => (k i).2.2.2.2.le)
  exact (lt_add_of_pos_right _ he).not_ge le

open Finset

theorem witness (min : H.ModularMinimal R) (T) {ε : ℝ} (he : 0 < ε) :
    ∃ (tests : Finset (Test X K)) (pairs : Finset (X × X)) (δ : ℝ), 0 < δ ∧
      ∀ {ι : Type} [Fintype ι] [Nonempty ι] (p : ι → Price X K),
        (∀ i, (p i).Law .trivial) → (∀ i, (p i).Respects R) →
        (∀ i t, t ∈ tests → value (p i) t ≤ value H t + δ) →
        (∀ i a, a ∈ pairs → (p i).gap .trivial a.1 a.2 ≤ dist a.1 a.2 + δ) →
        (∀ a ∈ pairs, dist a.1 a.2 ≤ (𝔼 i, (p i).gap .trivial a.1 a.2) + δ) →
        value H T ≤ (𝔼 i, value (p i) T) + ε := by
  obtain ⟨tests,pairs,d,hd,w⟩ := witness_one min T (half_pos he)
  let c := value H T / d
  have hc : 0 ≤ c := div_nonneg (value_nonneg min.toLaw _) hd.le
  have eq : c*d = value H T := div_mul_cancel₀ _ hd.ne'
  obtain ⟨δ,hδ,le,small⟩ : ∃ δ, 0 < δ ∧ δ ≤ d ∧ c*(pairs.card * (2*δ)) < ε/2 := by
    have f : Continuous (fun δ => c*(pairs.card * (2*δ))) := by fun_prop
    have e : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ ≤ d ∧ c*(pairs.card * (2*δ)) < ε/2 :=
      Eventually.and self_mem_nhdsWithin (eventually_nhdsWithin_of_eventually_nhds
        (Eventually.and (ge_mem_nhds hd)
          (f.continuousAt.eventually (gt_mem_nhds (by simpa using (half_pos he))))))
    exact e.exists
  refine ⟨tests,pairs,δ,hδ,?_⟩
  intro ι _ _ p hp hr high up low
  let D (i) (a : X × X) := dist a.1 a.2 + δ - (p i).gap .trivial a.1 a.2
  have nn (i) (a) (ha : a ∈ pairs) : 0 ≤ D i a := sub_nonneg.mpr (up i a ha)
  have local_bound (i) :
      value H T ≤ value (p i) T + ε/2 + c * ∑ a ∈ pairs, D i a := by
    rcases le_total d (∑ a ∈ pairs, D i a) with e|e
    · linarith only [eq,mul_le_mul_of_nonneg_left e hc,value_nonneg (hp i) T,he]
    refine le_add_of_le_of_nonneg (w _ (hp i) (hr i)
      (fun t ht => (high i t ht).trans (by linarith)) ?_)
      (mul_nonneg hc (sum_nonneg (nn i)))
    intro a ha
    have k := (single_le_sum (nn i) ha).trans e
    unfold D at k
    exact abs_le.mpr ⟨by linarith, by linarith [up i a ha]⟩
  have e := expect_le_expect (s := univ) (fun i _ => local_bound i)
  rw [Fintype.expect_const, expect_add_distrib,expect_add_distrib,Fintype.expect_const,
    ← mul_expect,expect_sum_comm] at e
  have k : ∑ a ∈ pairs, (𝔼 i, D i a) ≤ pairs.card * (2*δ) := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun a ha => ?_
    unfold D
    rw [expect_sub_distrib,Fintype.expect_const]
    linarith [low a ha]
  linarith only [e,mul_le_mul_of_nonneg_left k hc,small]

end OAI.NumberTheory.Langlands.Tensor.HeightProof
