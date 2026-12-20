module

public import OAI.NumberTheory.RankCircuits.XL.Auto.StrongK

/-!
# Reduction formulas and integral lifting
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


namespace KA

variable (N : ℕ) [NeZero N]

@[simp] lemma res_diagA (u : UnitHat) :
    res N (diagA u) = GL2.diagA (UnitHat.res N u) :=
  GL2.map_diagA (ZHat.res N) (UnitHat.val.toHomUnits u)

@[simp] lemma res_diagD (u : UnitHat) :
    res N (diagD u) = GL2.diagD (UnitHat.res N u) :=
  GL2.map_diagD (ZHat.res N) (UnitHat.val.toHomUnits u)

@[simp] lemma res_scalar (u : UnitHat) :
    res N (scalar u) = GL2.scalar (UnitHat.res N u) :=
  GL2.map_scalar (ZHat.res N) (UnitHat.val.toHomUnits u)

@[simp] lemma res_upper (u : ZHat) :
    res N (upper u) = GL2.upper (ZHat.res N u) :=
  GL2.map_upper (ZHat.res N) u

@[simp] lemma res_lower (u : ZHat) :
    res N (lower u) = GL2.lower (ZHat.res N u) :=
  GL2.map_lower (ZHat.res N) u

lemma exists_res_det (x : GL2 (ZMod N)) (u : UnitHat) (e : x.det = UnitHat.res N u) :
    ∃ k, res N k = x ∧ det k = u := by
  obtain ⟨k,rfl⟩ := res_surjective N x
  refine ⟨k * diagA ((det k)⁻¹ * u), ?_, ?_⟩
  · rw [det_res] at e
    rw [map_mul, res_diagA, map_mul, map_inv, e, inv_mul_cancel, map_one, mul_one]
  · rw [map_mul, det_diagA, mul_inv_cancel_left]

end KA

lemma exists_sg_lift {N : ℕ} [NeZero N] (x : GL2 (ZMod N)) (h : x.det = 1) :
    ∃ γ, sg _ γ = x := by
  obtain ⟨k,rfl,hk⟩ := KA.exists_res_det N x 1 (by simp [h])
  obtain ⟨γ,e⟩ := exists_sgK_res hk N
  exact ⟨γ, by rwa [← res_sgK]⟩

end OAI.NumberTheory.RankCircuits.XL.Auto
