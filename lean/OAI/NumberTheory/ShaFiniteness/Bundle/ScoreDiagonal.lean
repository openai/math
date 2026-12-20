module

public import OAI.NumberTheory.ShaFiniteness.Bundle.ScoreScale
import OAI.NumberTheory.Transcendence.Schanuel.CAT.PointedLimit

/-!
# Diagonalization and weighted scores
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace OAI.NumberTheory.ShaFiniteness

namespace ScoreScale

variable {I : Type} (s : ScoreScale I)

open OAI.NumberTheory.Transcendence.Schanuel.CAT in
/-- Read a prescribed countable list of observables simultaneously,
assuming they can be read approximately on each finite sublist. -/
theorem diagonal (hs : s.Free)
    {X : I → Type*} {K : Type*} [Countable K]
    (f : K → ∀ i, X i → ℝ) (t : K → ℝ) (p : ∀ i, X i → Prop)
    (h : ∀ (F : Finset K) ε, 0 < ε → ∃ x : ∀ i, X i,
      (∀ᶠ i in s.filter, p i (x i)) ∧
      ∀ k ∈ F, ∀ᶠ n in s.ultra, dist (s.total (fun i => f k i (x i)) n) (t k) < ε) :
    ∃ x : ∀ i, X i, (∀ᶠ i in s.filter, p i (x i)) ∧
      ∀ k, s.Reads (fun i => f k i (x i)) (t k) := by
  have : UL.Free s.ultra := UL.Free.of_nat hs
  obtain ⟨F,hF⟩ : ∃ F : ℕ → Finset K, Tendsto F atTop atTop := by
    exact exists_seq_tendsto _
  let e (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
  choose x xp xk using fun m => h (F m) (e m) (by unfold e; positivity)
  obtain ⟨d,hd,ed⟩ := UL.diagonal fun m =>
    (s.eventually.mp (xp m)).and ((F m).eventually_all.mpr (xk m))
  refine ⟨fun i => x (d (s.round i)) i, s.eventually.mpr ?_, fun k => Metric.tendsto_nhds.mpr ?_⟩
  · filter_upwards [ed] with n hn i hi
    rw [s.mem_row.mp hi]; exact hn.1 i hi
  · intro ε hε
    have he : Tendsto (fun n => e (d n)) s.ultra (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hd
    filter_upwards [ed, (hF.comp hd).eventually (eventually_ge_atTop {k}),
      he.eventually_lt_const hε] with n hn hk hε'
    have hk' : k ∈ F (d n) := hk (Finset.mem_singleton_self _)
    have eq : s.total (fun i => f k i (x (d (s.round i)) i)) n =
        s.total (fun i => f k i (x (d n) i)) n :=
      Finset.sum_congr rfl fun i hi => by beta_reduce; rw [s.mem_row.mp hi]
    rw [eq]
    exact (hn.2 k hk').trans hε'

end ScoreScale

end OAI.NumberTheory.ShaFiniteness
