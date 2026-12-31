module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Sail
public import OAI.ArithmeticGeometry.Langlands.FF.B.Basic

/-!
# Uniform bound on regular motions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole

open ArithmeticGeometry.Langlands

open FF Sen.CC

variable [Theory] {p : ℕ} [Fact p.Prime] {b : Band p}

theorem regular_bound {f} (hf : f ∈ regular b) :
    ∃ c : ℝ, ∀ ψ, Deep p (f ψ) c := by
  induction hf using Subring.closure_induction with
  | mem f h =>
    rcases h with ⟨x,rfl⟩ | ⟨x,rfl⟩
    · obtain ⟨c,hc⟩ := exists_deep p x
      exact ⟨c, fun _ => hc⟩
    · obtain ⟨c,hc⟩ := exists_deep p x
      refine ⟨c, fun ψ => hc.of_norm_le ((B.norm_le_iff ..).mpr fun s hs => ?_)⟩
      exact (B.gauss_map_le (hs := hs) ..).trans (B.gauss_le_norm _ hs)
  | zero => exact ⟨0, fun _ => deep_zero⟩
  | one => exact ⟨0, fun _ => deep_one⟩
  | add _ _ _ _ ih jh =>
    obtain ⟨_,h⟩ := ih
    obtain ⟨_,k⟩ := jh
    exact ⟨_, fun ψ => (h ψ).add_min (k ψ)⟩
  | mul _ _ _ _ ih jh =>
    obtain ⟨_,h⟩ := ih
    obtain ⟨_,k⟩ := jh
    exact ⟨_, fun ψ => (h ψ).mul (k ψ)⟩
  | neg _ _ ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_, fun ψ => (h ψ).neg⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole
