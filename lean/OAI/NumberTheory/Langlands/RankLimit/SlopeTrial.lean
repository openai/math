module

public import OAI.NumberTheory.Langlands.RankLimit.Reaches
public import OAI.NumberTheory.Langlands.TrialHN

/-!
# Trial for signals of HN
-/

open Filter OAI.NumberTheory.Langlands.Search

namespace OAI.NumberTheory.Langlands.RankLimit

variable {I : Type*} {U : UFrame I} {S : I → Type*} {c : I → ℝ} {M : Type*}
    [∀ i, CompleteLattice (S i)] [∀ i, Ranked (S i)] [∀ i, CutOK (S i)]
    [CompleteLattice M] [Ranked M] [CutOK M]
    {k : ∀ i, S i} {R : RankLimit U (fun i => RankIcc (bot_le : ⊥ ≤ k i)) c M}
    {d : ∀ i, S i → EReal} {q : ∀ i, S i → ℝ} {p : ∀ i, Score (S i)}
    {e : M → EReal} {Q : M → ℝ} {P : Score M}

public theorem Relaxes.slopeTrial
    (hd : R.Relaxes (fun i u => d i u.val) e)
    (hp : R.Reaches (fun i => (p i).slice bot_le) P)
    (hq : R.Revenue (fun i u => q i u.val) Q)
    (ha : ∀ᶠ i in U.f, ∃ D : Degree (S i),
      D.hn = p i ∧ ∀ u, D u = d i u + q i u) :
    Trial e Q P := by
  refine hd.trial hp.capsTrace ?_ hq
  filter_upwards [ha] with i hi
  obtain ⟨D, hp, hD⟩ := hi
  rw [← hp]
  exact (D.trial hD).low _

public theorem Reaches.revenue_low
    (hp : R.Reaches (fun i => (p i).slice bot_le) P) :
    R.Revenue (fun i u => (p i).pair (.ind u.val)) (fun u => P.pair (.ind u)) := by
  simpa only [Score.pair_ind_slice_low] using hp.revenue

end OAI.NumberTheory.Langlands.RankLimit
