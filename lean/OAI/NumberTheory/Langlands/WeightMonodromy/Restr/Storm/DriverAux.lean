module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Ancestral.Ancestry
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.Supply

/-!
# Driver retaining relations to the literal measurements

Follows `Packet.reelProof` (and its wiring in `ReelFinal`), retaining
the relation of the entropy kites with literal measurement tests.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm

open Thick Packet Filter
open scoped Dawn.Common

public theorem ancestralAux [Dawn.Common] [Dawn.DawnAPI] [FoundryAPI] [Sight.ParallelBase] :
    Ancestral := by
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  obtain ⟨c, hc, build⟩ := FoundryAPI.build
  refine ⟨c, hc, ?_⟩
  intro K P r hr Ω _ _ rate hrate
  obtain ⟨S⟩ := exists_stock P
  obtain ⟨L, ⟨m⟩⟩ := S.exists_limit
  obtain ⟨A, ds, law, price, withJets, agrees⟩ := build r hr S m
  let l : Panel.Law Ω := .canonical Ω rate
  let d (i : ℕ) : ℝ := i+1
  have fire (i : ℕ) : ∃ a : Source A.press Ω (d i),
      a.Good l ∧ ∃ f, Nonempty (Dawn.Trail f l a.toCartridge) := by
    have hd : 0 < d i := by unfold d; positivity
    choose f hf using S.supply m _ (A.len_tile_pos law hd) Ω hrate
    obtain ⟨a, ha, t⟩ := Dawn.DawnAPI.fire law price hc hd hf
    exact ⟨a, ha, f, t⟩
  choose a ha t using fire
  refine ⟨S, L, m, ds, A, d, a, l, withJets, agrees, Panel.Law.canonical_rate hrate.le,
    ⟨inferInstanceAs UFrame.omega.CI, law, price, ha, ?_⟩, t⟩
  exact (tendsto_atTop_mono (g := d) (fun _ => le_add_of_nonneg_right zero_le_one)
    tendsto_natCast_atTop_atTop).mono_left UFrame.omega_le_atTop

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm
