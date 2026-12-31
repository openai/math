module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Engine
public import OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Theorem
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.Supply

/-!
# Basic reel theorem from foundry, dawn and stock of Gaussian lifts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
open Thick Filter
open scoped Dawn.Common

theorem reelProof [Dawn.Common] [Dawn.DawnAPI] [BasicFoundryAPI] [Sight.ParallelBase] :
    ReelTheorem := by
  obtain ⟨c, hc, build⟩ := BasicFoundryAPI.build
  refine ⟨c, hc, ?_⟩
  intro K P r hr Ω _ _ rate hrate
  obtain ⟨S⟩ := exists_stock P
  obtain ⟨L, ⟨m⟩⟩ := S.exists_limit
  obtain ⟨A, law, price⟩ := build r hr S m
  let l : Panel.Law Ω := .canonical Ω rate
  let d (i : ℕ) : ℝ := i+1
  have fire (i : ℕ) : ∃ a : Source A.press Ω (d i), a.Good l := by
    have hd : 0 < d i := by unfold d; positivity
    choose f hf using S.supply m _ (A.len_tile_pos law hd) Ω hrate
    obtain ⟨a, ha, -⟩ := Dawn.DawnAPI.fire law price hc hd hf
    exact ⟨a, ha⟩
  choose a ha using fire
  let g : Reel r Ω := ⟨ℕ, UFrame.omega, A.press, d, a⟩
  refine ⟨l, g, Panel.Law.canonical_rate hrate.le, inferInstanceAs UFrame.omega.CI, law, price, ha, ?_⟩
  exact (tendsto_atTop_mono (g := d) (fun _ => le_add_of_nonneg_right zero_le_one)
    tendsto_natCast_atTop_atTop).mono_left UFrame.omega_le_atTop

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
