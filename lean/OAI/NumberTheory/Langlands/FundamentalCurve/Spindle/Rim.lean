module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.LimAll
import OAI.NumberTheory.Langlands.UFrame.Saturation

/-!
# Relative semicontinuity of relaxed limit charges
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open Entangle Filter Topology
variable {I : Type*} {U : UFrame I} [U.CI]

lemma moat {X : I → Type*} [∀ i, Nonempty (X i)] (d : ∀ i, X i → ℝ) (hd : ∀ i x, 0 ≤ d i x)
    (P : ∀ i, X i → Prop)
    (h : ∀ x : ∀ i, X i, Tendsto (fun i => d i (x i)) U.f (𝓝 0) → ∀ᶠ i in U.f, P i (x i)) :
    ∃ ε > 0, ∀ᶠ i in U.f, ∀ x, d i x < ε → P i x := by
  obtain ⟨e,-,he,ht⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ)
  by_contra! f
  have g (n) : ∀ᶠ i in U.f, ∃ x, d i x < e n ∧ ¬P i x := by
    exact f _ (he n).1
  obtain ⟨u,hu,hu'⟩ := U.diagonal g
  obtain ⟨x,hx⟩ := U.eventually_exists.mp (hu'.mono fun _ k => k _ le_rfl)
  have m := h x (squeeze_zero' (Eventually.of_forall fun i => hd ..)
    (hx.mono fun _ h => h.1.le) (ht.comp hu))
  obtain ⟨i,hi,k⟩ := (hx.and m).exists
  exact hi.2 k

variable {L : I → Type*} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
variable {M : Type*} [CompleteLattice M] [Ranked M] [MetricSpace M] [RankMetric M]
variable {J : Type} [Fintype J]

lemma rim {s : I → ℝ} (hs : ∀ i, 0 ≤ s i)
    {q : RankLimit U L s M} {c : ∀ i, Chart (L i) J} {d : Chart M J}
    (h : LimAll q c d) {A} (hA : A ∈ tests J) :
    UpperSemicontinuousOn (d.d A) {x | d.reg x} := by
  rintro m hm b hb
  obtain ⟨x,rfl,-⟩ := h.attain _ hm
  obtain ⟨u,hu,hu'⟩ := exists_between hb
  obtain ⟨ε,he,hε⟩ := moat (U := U) (fun i y => s i * rdist y (x i))
    (fun _ _ => mul_nonneg (hs _) (rdist_nonneg ..))
    (fun i y => (c i).reg y → s i * (c i).d A y < u) (fun y hy => by
      have e : q y = q x := q.eq_iff.mpr hy
      exact h.upper A hA y (e.symm ▸ hm) _ (e.symm ▸ hu))
  apply Metric.mem_nhdsWithin_iff.mpr
  refine ⟨_,he,?_⟩
  rintro n ⟨hn,k⟩
  obtain ⟨y,rfl,hy⟩ := h.attain _ k
  rw [Metric.mem_ball,dist_eq_rdist] at hn
  refine lt_of_le_of_lt (le_of_tendsto (hy.tendsto A) ?_) hu'
  filter_upwards [hε,hy.regular,(q.tendsto_rdist y x).eventually_lt_const hn] with i a b c
  exact (a _ c b).le

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
