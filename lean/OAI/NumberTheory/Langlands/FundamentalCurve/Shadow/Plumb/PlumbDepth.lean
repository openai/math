module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Plumb
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.ScoresBasic
import OAI.NumberTheory.Langlands.AdditiveTensorCategories
import OAI.NumberTheory.Langlands.BiproDefs

/-! # Uniform column test -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Plumb

open scoped Ac
open Filter Topology

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
variable (W : Wires A k)

variable {W} [W.Laws] (H : Fathom W)
variable {X Y Z : W.C} {ι : Type} [Fintype ι]
variable {x : Mor X X} {g : ι → Mor Y Y} {a : ι → Mor (Y ⊗ₒ X) (Y ⊗ₒ X)}

include H in
theorem zero (he : Eqn W x g a) (hg : ∀ i, W.score.Clear (g i))
    (hn : ¬ Covers W g) : x = 0 := by
  obtain ⟨_,f,_,hf,k⟩ := (H.uncover g hg).resolve_left hn
  have z : f ⊗ₐ x = 0 := by
    rw [← wr_seq_wl, he, Mor.seq_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [← Mor.seq_assoc, ← wr_seq, k]
    change (tRight X).map 0 ≫ₐ _ = _
    rw [AF.map_zero,Mor.zero_seq]
  rw [← W.score.rank_eq_zero,(W.tensorPair f x).rank,mul_eq_zero,
    W.score.rank_eq_zero,W.score.rank_eq_zero] at z
  exact z.resolve_left hf

private theorem pinch {M : Type} [TopologicalSpace M] {s : Set M} {p : M}
    {b : M × ℝ → ℝ} {r : ℝ}
    (hp : p ∈ s) (hb : ContinuousOn b {u | u.1 ∈ s}) (hr : b (p, 0) < r) :
    ∃ t : ℝ, 0 < t ∧ ∀ᶠ q in 𝓝 p, q ∈ s → b (q, 2*t) < r := by
  have c : Continuous (fun t => b (p, 2*t)) :=
    hb.comp_continuous (by fun_prop) fun _ => hp
  have k : ∀ᶠ t in 𝓝[>] (0:ℝ), b (p, 2*t) < r :=
    c.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hr))
  have e : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t,lt,ht⟩ := (e.and k).exists
  have d : ContinuousOn (fun q => b (q,2*t)) s :=
    hb.comp (by fun_prop) fun _ h => h
  exact ⟨_,lt,eventually_nhdsWithin_iff.mp ((d p hp).eventually (gt_mem_nhds ht))⟩

include H in
theorem positive [W.Regular] {p}
    (hx : 0 < W.size X) (he : Eqn W x g a) (hp : At W x g a p)
    (hn : ¬ Covers W (fun i => W.score.tan (A.inc p) (g i))) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ q in 𝓝 p, At W x g a q → (r : EReal) ≤ W.score.depth (A.inc q) x := by
  obtain ⟨_,f,hf,n,k⟩ := (H.uncover _ (fun i =>
    W.score.clear_tan (hp.2.1 i))).resolve_left hn
  let s := {q | At W x g a q}
  have good i {q} (hq : q ∈ s) : W.score.StrictAt (A.inc q) (f ≫ₐ g i) :=
    W.seq.strictAt (hf.strictAt _) (hq.2.1 i)
  let b : G.Pt × ℝ → ℝ := fun u => 2 * ∑ i, W.score.q (A.inc u.1) u.2 (f ≫ₐ g i)
  have c : ContinuousOn b {u | u.1 ∈ s} := by
    apply continuousOn_const.mul
    apply continuousOn_finsetSum
    intro i _
    exact (Scores.Regular.cont (good i hp).rat).mono fun _ h => good i h
  have z : b (p, 0) = 0 := by
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro i _
    rw [← W.score.rank_tan (good i hp),
      W.seq.tan (hf.strictAt _) (hp.2.1 i), W.score.tan_clear _ hf, k i,
      W.score.rank_zero]
  obtain ⟨t,ht,h⟩ := pinch (s := s) (p := p) hp c (z.trans_lt (W.score.rank_pos.mpr n))
  refine ⟨_,ht, ?_⟩
  filter_upwards [h] with q hq
  intro u
  apply H.detect ht hx he u (hf.strictAt _)
  rw [W.score.q_clear _ _ hf]
  exact hq u

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Plumb

