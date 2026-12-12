module

public import OAI.NumberTheory.Transcendence.Schanuel.ArithmeticPlane.Approximation
public import OAI.NumberTheory.Transcendence.Schanuel.Kummer.Displacement

/-!
# Kummer displacement vectors on a packet

They lie on the 2-adic plane defined by `W`. Together with the
cyclotomic character they describe transport of lifts in the Kummer
tower. The `shoot` condition says the affine transport sends a
certain prescribed point to zero modulo the finite level.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ArithmeticPlane.ApproxData

open Places Kummer

variable {ι : Type} [Fintype ι] {J : Type} [Fintype J]
  {K : IntermediateField ℚ ℂ} {y z : Option ι → K} {U : Ultrafilter ℕ}
  (P : ApproxData J y z U) {n : ℕ} {σ : Arch} {u : J → ℤ}

/-- Kummer displacement from the center. -/
def b (n : ℕ) (σ : Arch) (i : Option ι) : ℤ_[2] :=
  shift σ (P.L n 1 i) (P.L n σ i)

lemma b_none (hσ : σ ∈ P.packet n u) : P.b n σ none = (χ σ).val - 1 := by
  rw [b, P.period hσ, P.period (P.center n), shift_theta]

lemma b_valid (hσ : σ ∈ P.packet n u) (i) :
    σ (Complex.exp (P.L n 1 i)) = Complex.exp (P.L n σ i) := by
  rw [P.exp hσ, P.exp (P.center n)]
  rfl

lemma b_linear (hσ : σ ∈ P.packet n u) (i) :
    (P.p n : ℤ_[2]) * P.b n σ i =
      ∑ j, (P.W n i j : ℤ_[2]) * P.b n σ (P.pivot j) := by
  have lin (a : ℤ) k :
      (a : ℤ_[2]) * P.b n σ k =
        shift σ (a * P.L n 1 k) (a * P.L n σ k) := by
    simpa only [b, zsmul_eq_mul] using (shift_zsmul (P.b_valid hσ k) a).symm
  rw [← Int.cast_natCast, lin, Int.cast_natCast, P.linear hσ, P.linear (P.center _)]
  simp only [lin]
  apply shift_sum
  intro j
  rw [Complex.exp_int_mul, Complex.exp_int_mul, map_zpow₀, P.b_valid hσ]

local notation "τ" => 2 * (Real.pi : ℂ) * Complex.I

lemma b_shoot (hσ : σ ∈ P.packet n u) (i) :
    (2 : ℤ_[2]) ^ P.d n ∣ P.b n σ i + (χ σ).val * ((P.W n).mulVec u i : ℤ_[2]) := by
  let t := (P.W n).mulVec u i
  have h₁ : σ (Complex.exp τ) = Complex.exp 0 := by simp
  have h₂ : σ (Complex.exp (t • τ)) = Complex.exp (t • (0 : ℂ)) := by
    rw [zsmul_eq_mul, zsmul_eq_mul, Complex.exp_int_mul, Complex.exp_int_mul, map_zpow₀, h₁]
  rw [mul_comm, ← shift_theta_zero σ, ← zsmul_eq_mul, ← shift_zsmul h₁,
    b, ← shift_add (P.b_valid hσ i) h₂]
  rw [← Ideal.mem_span_singleton, ← Nat.cast_ofNat (R := ℤ_[2]), ← PadicInt.ker_toZModPow,
    RingHom.mem_ker]
  apply toZModPow_shift
  · rw [Complex.exp_add, map_mul, P.b_valid hσ, h₂, Complex.exp_add]
  · rw [smul_zero, add_zero, zsmul_eq_mul, mul_comm _ τ, P.shoot hσ]
    simp

end OAI.NumberTheory.Transcendence.Schanuel.ArithmeticPlane.ApproxData
