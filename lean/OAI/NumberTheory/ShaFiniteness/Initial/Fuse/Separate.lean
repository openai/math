module

public import OAI.NumberTheory.ShaFiniteness.FS.BranchAPI
import OAI.NumberTheory.RankCircuits.Place.Split

/-! Split primes for separating branches. -/

public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Script

open OAI.NumberTheory.RankCircuits NumberField

variable (D : Script)

structure Separates (u : FinPlace D.K) : Prop where
  unram : Unram D.K u.1
  inj : Function.Injective (fun σ => VPlace.mk (D.emb u.2 σ))

theorem exists_separates (n : ℕ) : ∃ u, D.Separates u ∧ n < u.1.val := by
  obtain ⟨p, hp, v, ρ, hρ⟩ := exists_split_galois D.K (max n (discr D.K).natAbs)
  have hu : Unram D.K p := by
    rw [Unram, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]
    exact fun h => (lt_of_le_of_lt (le_max_right ..) hp).not_ge
      (Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero D.K)) h)
  refine ⟨⟨p, v⟩, ⟨hu, ?_⟩, lt_of_le_of_lt (le_max_left ..) hp⟩
  intro σ τ h
  have w (y : D.K) : ‖v ((σ * τ⁻¹) y)‖ = ‖v y‖ :=
    (VPlace.mk_eq_mk.mp h (τ⁻¹ y)).trans (by
      change ‖v (τ (τ.symm y))‖ = _
      rw [AlgEquiv.apply_symm_apply])
  rw [← mul_inv_eq_one]
  refine (unram_iff_inertia v).mp hu _ ((mem_padInertia ..).mp ?_)
  intro x

  change (σ * τ⁻¹) • x - x ∈ padCenter v
  have k : ‖v ((x:D.K) - (ρ x).val)‖ < 1 := by rw [map_sub, map_natCast]; exact hρ x
  have l : ‖v ((σ * τ⁻¹) x - (ρ x).val)‖ < 1 := by
    simpa only [map_sub, map_natCast] using ((w ((x:D.K) - (ρ x).val)).trans_lt k)
  have aux (y : 𝓞 D.K) (hy : ‖v ((y : D.K) - (ρ x).val)‖ < 1) :
      y - ↑(ρ x).val ∈ padCenter v := (mem_padCenter ..).mpr (by
        change ‖v (algebraMap (𝓞 D.K) D.K (y - _))‖ < 1
        rw [map_sub (algebraMap _ _), map_natCast]; exact hy)
  simpa using sub_mem (aux ((σ * τ⁻¹) • x) l) (aux x k)

theorem one_div_g_le_weight {p} (v : VPlace D.K p) :
    1 / D.g ≤ v.weight := by
  have : Nonempty {w : FinEmb D.K p // VPlace.mk w = v} := ⟨⟨_, VPlace.mk_rep v⟩⟩
  rw [VPlace.weight, Nat.card_eq_fintype_card (α := FinEmb D.K p), D.card_finEmb]
  refine div_le_div_of_nonneg_right ?_ D.g_pos.le
  exact_mod_cast Nat.card_pos

end OAI.NumberTheory.ShaFiniteness.Script
