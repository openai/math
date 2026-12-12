module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.TateSys
public import OAI.NumberTheory.Transcendence.MumfordTate.Padic.CrDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketTate

/-! # Crystalline Frobenius on the Tate system -/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate
open Groups Deep

theorem tateSys_tateSquare : B.TateSquare tateSys := by
  intro p
  refine ⟨tateCyclo p, fun ι => ?_⟩
  rw [tateSys_pp_apply, map_neg, neg_sq]
  rfl

theorem tateSys_etTate : tateSys.EtTate :=
  tateSys_rho_apply

theorem tateSys_crystalline (p ι) : tateSys.Crystalline p ι where
  forward _ _ := by
    rw [tateSys_pp_apply, crSubring_iff]
    exact neg_mem (BC.t_mem _)
  inverse _ _ := by
    rw [← gl1_val, map_inv, Units.val_inv_eq_inv_val, gl1_val,
      tateSys_pp_apply, ← map_inv₀, crSubring_iff, inv_neg]
    exact neg_mem (BC.t_inv_mem _)

theorem tateSys_cr (p : Nat.Primes) (ι) :
    tateSys.cr pPhi p ι () () = (p.val : ℂ)⁻¹ := by
  rw [RSys.cr, Phi.over_bot, ← gl1_val, map_mul, Units.val_mul, gl1_val, gl1_val]
  change _ * pPhi p ι ((tateSys.pp p ι)⁻¹ () ()) = _
  rw [← gl1_val ((tateSys.pp p ι)⁻¹), map_inv, Units.val_inv_eq_inv_val, gl1_val,
    tateSys_pp_apply, map_neg, map_inv₀, map_neg, pPhi_t]
  rw [inv_neg, neg_mul_neg, mul_inv_rev, ← mul_assoc,
    mul_inv_cancel₀ ((map_ne_zero (pEmbed p ι)).mpr (BD.t_ne _)), one_mul]

theorem tateSys_crTate : tateSys.CrTate pPhi :=
  Filter.Eventually.of_forall fun p ι => by simp [tateSys_cr]

end OAI.NumberTheory.Transcendence.MumfordTate
