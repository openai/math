module

public import OAI.NumberTheory.Langlands.SemiRotor
import OAI.NumberTheory.Langlands.RotorRank
import OAI.NumberTheory.Langlands.SemiAct.ProofTint.RotorTint
import Mathlib.Tactic.GCongr

/-!
# Rotor theorem

Paper 4 §44. Conclude from the affine version in `SemiAct.ProofTint.RotorTint`.
-/

namespace OAI.NumberTheory.Langlands.SemiAct

open scoped Ac
open Spigot

noncomputable section

variable {N C : Ac} [Tensor N] [Abel C]
variable {r : N → ℝ} (ℓ : Length C ℝ) (S : SemiAct C N)
variable {X Z : C} {Y : N} (f : Mor (S X Y) Z)

namespace ProofRotor

variable {S ℓ} (σ : S.RotorSpec r ℓ) {v : Spigot Y} (hv : v.Rotor r)
include σ hv

theorem found {ε : ℝ} (he : 0 < ε) :
    ∃ (E : N) (A : Sb (S X E)) (B : Sb (S Z E)), 0 < r E ∧
      S.Hall (S.carried f E) A B ∧
      ℓ (S X E) - ℓ.sb A + ℓ.sb B ≤ (ℓ.rk (S.insert v.val f) + ε) * r E := by
  obtain ⟨w,A,G,pos,s,_,low⟩ := ProofTint.affineHall 0 f σ hv he
  have z : S.map (0 : Mor X Z) (aid v.carrier) = 0 := (S.right _).map_zero ..
  exact ⟨_,A,G,pos,s,by simpa only [ProofTint.B,z,zero_add] using low⟩

theorem dominates {A B : N} (g : Mor A (Y ⊗ₒ B)) (ha : r A = 1) (hb : r B = 1) :
    ℓ.rk (S.insert g f) ≤ ℓ.rk (S.insert v.val f) := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨E, _, _, hpos, h, low⟩ := found f σ hv he
  have high := σ.rk_le_hall g h
  rw [σ.rk_insert_carried, ha, hb, mul_one, mul_one] at high
  exact le_of_mul_le_mul_right (high.trans low) hpos

end ProofRotor
end
end OAI.NumberTheory.Langlands.SemiAct

/-- Rotor theorem. -/
public theorem OAI.NumberTheory.Langlands.semiRotorKit : SemiRotorKit where
  rotor σ := fun hv => {
    hall := fun f => SemiAct.ProofRotor.found f σ hv
    dominates := fun f => SemiAct.ProofRotor.dominates f σ hv
    pencil := by
      intro X X' Z Z' a b f E F g he hf
      rw [σ.rk_pencil, σ.rk_pencil, he, hf, hv.rank]
      gcongr
      exact SemiAct.ProofRotor.dominates _ σ hv g he hf }

/-- Rotor theorem, unital case. -/
public theorem OAI.NumberTheory.Langlands.rotorKit : RotorKit := semiRotorKit.unital
