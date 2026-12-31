module

public import OAI.NumberTheory.Langlands.CubeRotor
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Power
import OAI.NumberTheory.Langlands.NormalizeHall
import OAI.NumberTheory.Langlands.RotorKit

/-!
# Rotor Hall with unit carrier in a powered observation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Power

open scoped Ac


variable {B : Bench} {H : Heart} {e : B.Eye H} (w : e.Power)

theorem rotorSpec (co : w.T.Coherent) : w.T.RotorSpec B.rank (len H.C) where
  rank := ⟨B.rank_nonneg, fun i => B.rank_eq (B.F.iso i), B.rank_bip, B.rank_tensor⟩
  coherent := co
  right_exact Y := (w.scales Y).exact
  len X Y := ((w.scales Y).len_mul X).trans (mul_comm ..)

/-- Rotor Hall with unit carrier. -/
theorem hall_unit (co : w.T.Coherent)
    {X Z : H.C} {Y : B.N} {v : Spigot Y} (hv : v.Rotor B.rank)
    (f : Mor (w.T X Y) Z) {ε : ℝ} (he : 0 < ε) :
    ∃ (E : B.N) (U : Sb (w.T X E)) (V : Sb (w.T Z E)), B.rank E = 1 ∧
      w.T.Hall (w.T.carried f E) U V ∧
      len H.C (w.T X E) - (len H.C).sb U + (len H.C).sb V ≤
        (len H.C).rk (w.T.insert v.val f) + ε := by
  have σ := w.rotorSpec co
  let : RotorKit.{0,0} := rotorKit
  exact (RotorKit.rotor σ hv).hall_unit σ B.has_rank f he

end OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Power
