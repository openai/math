module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Ray
public import OAI.ArithmeticGeometry.Langlands.Pack.Arithmetic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.HeightPack

/-!
# Geometry/arithmetic interfaces at the summit
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open ArithmeticGeometry.Langlands

/-- Transfers, as requested by Scalar Arithmetic. -/
structure Transfers (M : Mission) : Prop where
  transfer : Pack.Transfer (M.value M.d)
  chain : Pack.Chain (M.value 0)
  corner : Pack.Corner (M.value M.d)

structure Sweeps (M : Mission) : Prop where
  shallow : Pack.NoShallow Pack.realBase (M.value M.d)
  deep : Pack.NoDeep True Pack.realBase (M.value M.d)

variable {K : Type} [Group K] [TopologicalSpace K]

open Real

/-- Strong certificate: also the log-star bound on coefficient houses.
Together with integrality of scaled roots, this implies the MS Weil
height bound on eigenvalues. -/
structure TopPack (τ : URep K) (d : ℕ) (good : Nat.Primes → Prop)
    (h : Nat.Primes → K) extends HeightPack τ d good h where
  sharp : ∃ C : ℝ, 0 < C ∧ ∀ p, good p → ∀ i (σ : E →ₐ[ℚ] ℂ) (n : ℕ),
    log p.val ≤ exp^[n] 1 →
      ‖σ ((poly p).coeff i)‖ ≤ exp (C^(n+1) * log p.val)

namespace Summit

variable (M : Mission)

lemma value_factor (d : ℕ) (p : Nat.Primes) (j : ℕ) :
    M.value d p j = ((p.val : ℝ) ^ d)^j * M.scalar p j := by
  unfold Mission.value
  rw [exp_nat_mul, exp_nat_mul,exp_log, pow_right_comm]
  exact_mod_cast p.property.pos

lemma untwist : Pack.twisted (-(M.d:ℤ)) (M.value M.d) = M.value 0 := by
  funext p j
  have : (p.val : ℝ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  rw [Pack.twisted,value_factor,M.value_zero,zpow_neg,zpow_natCast,
    pow_right_comm (p.val : ℝ) M.d,inv_mul_cancel_left₀ (by positivity)]

lemma scalar_result (a : Pack.Paper8Arithmetic) (t : Transfers M) (s : Sweeps M)
    (p : Pack.LocalPack (M.value M.d) Pack.realBase) (w : Pack.PowerSum (M.value M.d)) :
    Pack.House (M.value M.d) ∧ Pack.RootsIntegral (M.value M.d) :=
  a _ w (-(M.d:ℤ)) t.transfer (by rw [untwist]; exact t.chain) t.corner p s.shallow s.deep

end Summit
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
