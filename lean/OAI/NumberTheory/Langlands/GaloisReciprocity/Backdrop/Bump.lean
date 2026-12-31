module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop.SceneDefs
public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveHave
import OAI.LieTheory.Langlands.Bump
import OAI.NumberTheory.Langlands.TimeGroup.Test
import OAI.NumberTheory.Langlands.LieInstance

/-! Local profile bumps on a backdrop. -/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop

open LieTheory.Langlands

open ArithmeticIntersections FundamentalCurve Function TimeGroup Topology

public theorem exists_profile {B : Base} [B.Valid] {T : Tower B} [T.Valid]
    [HaveLevelWave] [WaveTheory.{0}] (c : Backdrop T) {s : Set c.sky.Z} (hs : s ∈ 𝓝 1) :
    ∃ f : Profile c.sky.G,
      Continuous f ∧ support f ⊆ s ∧ 0 < f.mass ∧ c.sky.energy f ≠ ⊤ := by
  obtain ⟨b, hb, hc, hs, hn, hm⟩ := exists_smooth_nonneg_integral_one (kappa c.q.G) hs
  let f : Profile c.q.G :=
    ⟨b, ⟨hb.continuous.measurable, hc, hc.exists_bound_of_continuous hb.continuous⟩, hn⟩
  refine ⟨f, hb.continuous, subset_closure.trans hs, one_pos.trans_eq hm.symm, ?_⟩
  refine (Tower.motion_wave c.q).cost.finite (F := f.signal) ⟨?_, f.signal.hasCompactSupport⟩
  rw [funext f.signal_apply]
  exact ((smooth_time (G := c.q.G)).postcomp
    (show ContDiff ℝ _ (fun t : ℝ => Real.exp (t/2)) by fun_prop)).mul hb

end OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop
