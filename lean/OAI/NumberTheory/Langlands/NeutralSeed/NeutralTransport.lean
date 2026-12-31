module

public import OAI.NumberTheory.Langlands.NeutralSeed
import OAI.NumberTheory.Langlands.SeedTransport

/-! # Transport neutral separation under scaling -/

namespace OAI.NumberTheory.Langlands

open NFlag

variable {C D : Ac} [Abel C] [Abel D] [Measured C] [Measured D] [QLinear C] [QLinear D]

public theorem NeutralSeed.transport {c : ℝ} {d₀ : ℕ} (hs : NeutralSeed C c d₀)
    {A : AF C D} {r : ℝ} (h : A.Scales r) (hr : 0 < r) :
    NeutralSeed D c d₀ := by
  intro I _ hi J _ g hg a ha cost
  obtain ⟨P,p,n,F,w,m,b,l,s⟩ := hs I hi J g hg a ha cost
  refine ⟨A P, by rw [h.len_mul]; exact mul_pos hr p, n, F.array A, w, m, b, ?_, s.trans_eq ?_⟩
  · intro j i hi k hk hw
    have t := A.map_sends (l j i hi k hk hw)
    unfold array
    rw [ge_along, ge_along, Mor.sends_iff_push, ← Mor.seq_push, ← A.biproIso_scalar,
      Mor.seq_push]
    exact Mor.push_mono _ (Mor.sends_iff_push.mp t)
  · have k := F.pairScale_other h
    symm
    unfold realSwitch
    rw [k.eval, ← mass_sb_top, k.top, mass_sb_top, mul_div_mul_left _ _ hr.ne']

end OAI.NumberTheory.Langlands
