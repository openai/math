module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fresco
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Funding
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Limits subject to a funding bound
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

open DG Filter Topology

variable
    {ι : Type} {L : Lab ι} {V : L.Venue} {F : Submodule ℂ (V.C.Obj → ℂ)}
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]

theorem FundClosed.preimage
    (a : V.FundClosed F) (h : V.Staffed)
    (f : E →ₗ[ℂ] (V.C.Obj → ℂ)) {z} (hz : z ∈ L.tube)
    {C : ℝ} (hc : 0 ≤ C) (b : ∀ x, V.Funds z (C * ‖x‖) (f x)) :
    IsClosed {x | f x ∈ F} := by
  have hf : Continuous f := by
    refine continuous_pi fun X => ?_
    exact (((LinearMap.proj X).comp f).mkContinuous (C * (V.P.fare z X).m)
      (fun x => by rw [mul_right_comm]; exact b x X)).continuous
  refine isClosed_iff_frequently.mpr fun x hx => ?_
  have xb : ∀ᶠ y in 𝓝 x, ‖y‖ < ‖x‖+1 :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (lt_add_one ‖x‖)
  exact show f x ∈ F from
    (isClosed_iff_frequently.mp ((a z hz (C * (‖x‖+1))).preimage hf)
      x ((hx.and_eventually xb).mono fun y hy =>
      ⟨hy.1, (b y).mono h.bench (L.tube_subset_ctube hz)
        (mul_le_mul_of_nonneg_left hy.2.le hc)⟩)).1

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
