module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.VaporAPI
public import OAI.NumberTheory.Langlands.BUP.UltraAPI
import OAI.NumberTheory.Langlands.BUP.Matches.UltraPhase
import OAI.NumberTheory.Langlands.Price.Display

/-! # Cost bounds -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open _root_.Filter

public theorem climb [BUP.Law] [Price.InitialAPI] : VaporPriceAPI := by
  have hp : ∀ {D : TriCat.{0}} {P : Price D} {χ B},
      Rise P χ B → Calibration.Bound P χ B := by
    rintro D P χ B ⟨I, U, _, C, _, K, q, a, ψ, cost, recv⟩ Y
    obtain ⟨X, ⟨e⟩⟩ := a.matchPrice.valid.exists_rep (a.acc.untri.obj Y)
    rw [← a.display.mass Y, ← Price.mass_iso _ e]
    exact le_of_tendsto_of_tendsto' (recv Y X ⟨e.symm⟩).abs
      ((a.matchPrice.tendsto_mass X).const_mul B)
      (fun i => cost i (X.val i))
  refine ⟨hp, ?_⟩
  rintro D ι L P χ m k ben ⟨S, c, B, pos, w⟩
  refine thrift_of_dyadic ben c pos ?_
  filter_upwards [w] with n h
  obtain ⟨z, zK, zT, t⟩ := h
  exact ⟨z, zK, zT, hp t⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
