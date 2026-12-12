module

public import OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Sheets
import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.FiniteCover
import OAI.NumberTheory.Transcendence.Schanuel.Holonomy.Analytic

/-!
# Compact cores and local markings
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.PathProfiles

open Filter Holonomy PathTransport Topology
variable {p : Pole} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {I : Type*} {l : Filter I}

lemma core_limit {d : I → Dot p} {d₀} (h : Tendsto d l (𝓝 d₀)) :
    ∃ H, 1 ≤ H ∧ ∀ᶠ i in l, Meromorphic.Core p.line H (d i).z := by
  obtain ⟨H,c,ge⟩ := ((EllipticReturn.into_core isCompact_singleton
    (Set.singleton_subset_iff.mpr (mem_base d₀))).and (eventually_ge_atTop 0)).exists
  have h₀ := c _ (Set.mem_singleton d₀.z)
  refine ⟨H + 1,by linarith, ?_⟩
  filter_upwards [((Dot.continuous_z.tendsto _).comp h).eventually
    (Metric.closedBall_mem_nhds _ (Real.exp_pos (-(H+1))))] with i hz
  exact h₀.near ge hz

variable [HasMarkedCover]

lemma mark_move (d : Dot p) :
    ∀ᶠ e in 𝓝 d, ∀ n b L (j : ι),
      (mark n b L j d).move e.z = mark n b L j e := by
  filter_upwards [(Dot.continuous_z.tendsto d).eventually d.eventually_sees, d.go_z_near]
    with e h eq n b L j
  rw [← mark_go _ _ _ _ h, eq]

end OAI.NumberTheory.Transcendence.Schanuel.PathProfiles
