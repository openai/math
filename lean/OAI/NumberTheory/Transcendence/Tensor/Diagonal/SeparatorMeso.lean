module
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.MesoSpec
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorGraded
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorFast
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bound

/-!
# Mesoscopic separator

Apply the local separator scheme at an intermediate scale, with a cheap
test. Combined with the bounded-scale scheme this supports two-stage
diagonalization.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Graded

set_option exponentiation.threshold 6000

namespace Separator.Fast
variable [Numeric]

theorem cheap {M Q t : ℕ} (b : Budget)
    (room : 4*M+1 ≤ 2 ^ b.fuel 0)
    (room' : 1024*Q ≤ 2 ^ b.fuel 0)
    (time : t+1 ≤ b.fuel 0) (k) (fuel : b.fuel 34 ≤ k) :
    (alphabet M t).Fast b.w k ∧
    (Codec.fin M).Easy b.w (alphabet M t).src k key ∧
    Diagonal.Test b.w (input M t).env.src k (Separator.Test Q) := by
  have abc := recognize room time
  refine ⟨abc.fast.mono ((b.mono (by decide)).trans fuel), ?_, ?_⟩
  · exact (Codec.Easy.id (alphabet M t)).fst.apply (Fin.last t)
  · let src := (input M t).env.src
    have easy : (input M t).env.Easy b.w src (b.fuel 9) id := .id _

    have recInput := (Numeric.fin b M (by omega)).prod abc
    have len := recInput.fast.len_le
    have short := ((Numeric.fin b 4 four).mono (by decide : 1 ≤ 9)).fast.len_le
    have info : Info ⟨b, src⟩ 9 (input M t) id :=
      ⟨⟨len, easy.self⟩, fun i => ⟨len, (easy.nbr i).fst⟩, fun i => ⟨short, (easy.nbr i).snd⟩⟩
    exact (test info room' (Nat.le_of_lt time)).test.mono fuel

variable (s : Scale)

abbrev base := (10:ℕ)^24

def budget : Budget where
  w := s.mesoWidth
  fuel n := s.B (base * 32^n)
  big n := by
    have : base ≤ base * 32^n :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    exact (show 4096 ≤ s.B base by diag_bound s).trans (s.B_mono this)
  pow n := by rw [pow_succ (32:ℕ), ←s.B_mul, mul_assoc]

omit [Numeric] in
theorem fuel_low : (budget s).fuel 0 = s.B base := by
  change s.B (base * 32^0) = _
  rw [pow_zero, mul_one]

abbrev Q := s.B (10^902)
abbrev depth := (10^905) * s.T

theorem meso : Nonempty (MesoScheme s) := by
  have ha : 2*s.mesoShrink ≤ Q s := by diag_bound s
  have hb : 4 * Q s ≤ 2 ^ depth s := by diag_bound s
  have hK : 1025 ^ (4096 * depth s) * (Q s * 4 + 1) ≤ s.mesoSize := by diag_bound s
  have fuel : (budget s).fuel 34 ≤ s.mesoBudget := by
    change s.B (base * 32^34) ≤ _
    diag_bound s
  have room : 4*s.mesoNames+1 ≤ 2 ^ (budget s).fuel 0 := by rw [fuel_low]; diag_bound s
  have room' : 1024 * Q s ≤ 2 ^ (budget s).fuel 0 := by rw [fuel_low]; diag_bound s
  have time : 4096 * depth s + 1 ≤ (budget s).fuel 0 := by rw [fuel_low]; diag_bound s
  obtain ⟨fast, key, test⟩ := cheap _ room room' time _ fuel
  exact ⟨⟨scheme s.mesoNames _ _ ha hb hK, alphabet _ _, fast, key, test⟩⟩

end Separator.Fast

public theorem HasMeso.assemblyStep [Numeric] : HasMeso := ⟨Separator.Fast.meso⟩
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
