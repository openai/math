module

public import OAI.NumberTheory.Transcendence.Schanuel.ComplexGL.Fourier
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Digits
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.DigitPhase

open ComplexGL Complex

/-- The +,− copies are to ensure determinant one. -/
def digitPulse (n : ℕ) (z : ℂ) (a : Bits n) (i : Bits n × Fin 2) : ℂ :=
  if i.2 = 0 then z * i.1.val * a.val else -(z * i.1.val * a.val)

def digitPhase (n : ℕ) (z : ℂ) (a : Bits n) : ComplexGL (Bits n × Fin 2) :=
  wave (digitPulse n z a)

def tick (n : ℕ) : ℂ := 2 * Real.pi * I / (2 : ℂ)^n

@[simp] theorem re_tick (n : ℕ) : (tick n).re = 0 := by
  rw [tick, show (2 : ℂ)^n = ((2^n : ℝ):ℂ) by simp, div_ofReal_re]
  simp

theorem norm_tick (n : ℕ) : ‖tick n‖ ≤ 8 / 2^n := by
  simp [tick, abs_of_pos Real.pi_pos]
  gcongr
  linarith [Real.pi_le_four]

theorem digitPhase_congr (n : ℕ) {z w : ℂ} (h : exp z = exp w) :
    digitPhase n z = digitPhase n w := by
  funext a
  apply Units.ext
  simp only [digitPhase, wave_val]
  congr 1
  funext i
  unfold digitPulse
  have aux (u : ℂ) (m : ℕ) : exp (u * m) = exp u ^ m := by rw [mul_comm, exp_nat_mul]
  split <;> simp only [exp_neg, aux, h]

/-- At the point tick, the digit phase is a masked shear by this same digit. -/
theorem digitPhase_tick (n : ℕ) :
    ∃ U : ComplexGL (Bits n × Fin 2), Uni U ∧ ∀ a,
      digitPhase n (tick n) a =
        U * (perm (Equiv.addRight a)).kronecker (1 : ComplexGL (Fin 2)) * U⁻¹ := by
  let idx (i : Bits n × Fin 2) := if i.2 = 0 then i.1 else -i.1
  obtain ⟨U,hU,H⟩ := char_conj (fun i x => ZMod.stdAddChar (idx i * x))
    (by simp) (by simp [mul_add, AddChar.map_add_eq_mul])
    (fun b i j h => by
      have h := ZMod.injective_stdAddChar (h 1)
      by_cases e : b = 0 <;> simpa [idx, e] using h)
  refine ⟨U,hU,fun a => H _ _ ?_⟩
  rw [digitPhase, wave_val]
  congr 1
  funext i
  let j : ℤ := (if i.2 = 0 then (i.1.val:ℤ) else -(i.1.val:ℤ)) * a.val
  have hj : (j : Bits n) = idx i * a := by simp [j, idx]
  rw [← hj, ZMod.stdAddChar_coe]
  congr 1
  simp only [j, digitPulse, tick]
  split <;> push_cast <;> ring

end OAI.NumberTheory.Transcendence.Schanuel.DigitPhase
