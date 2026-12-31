module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Gild
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller.Select
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ConeCost
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Twinkle glow bound

Fee estimate from sampling any path in an aggregate.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller

open PIT FullTest Supply Filter

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}
variable {x : Col → ℝ} {m : I → Marker} {a : Batch M.N}
open scoped Topology

public theorem fits (hp : Aboard s p) (h : Twinkle s x m a) :
    ∃ c, ∀ᶠ i in s.U.f, (p i).ν (glow p a i) ≤ c := by
  refine ((budget h).tender hp.full (a.centers p) _ ?_).limited ?_
  · filter_upwards [align h] with i e
    exact ⟨((Dial.basic e).seam (powerLine hp.full i)).iso⟩
  refine Limited.select a.words
    (fun i A => (p i).ν ((p i).eval (M.V i A)) / (s.s i).unit (m i))
    (fun A k => ?_) (fun _ => inferInstance)
  have f := flash h k
  obtain ⟨R, _, _, test⟩ := f.test
  obtain ⟨c, b⟩ := hp.bound
  obtain ⟨v, pos⟩ := hp.positive
  obtain ⟨_, _, _, checks⟩ := pos.checks R 1 1 zero_lt_one zero_lt_one
  refine ⟨c * (v x + 1 + 1), ?_⟩
  filter_upwards [test, b, checks, (pos.continuous.tendsto x |>.comp f.limit).eventually
    (ge_mem_nhds (lt_add_one _))] with i a e j u
  rw [(hp.furnished i).ν_eval, mul_div_assoc]
  exact mul_le_mul e
    ((sub_le_iff_le_add'.mp (abs_le.mp (j.rank a.1)).2).trans (add_le_add_left u 1))
    (div_nonneg (Bench.rank_nonneg ..) (Scale.unit_pos ..).le)
    (((hp.furnished i).unit_pos).le.trans e)

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller
