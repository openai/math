module

public import OAI.NumberTheory.Langlands.LatticeModifications.Period.Foundation
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.MarkBasic

/-!
# Physical lattice and volume
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Period

open Matrix Compression Real

variable {p : ℕ} [Fact p.Prime]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable (Λ : Period ι)

instance isML : IsML Λ.ml := by
  obtain ⟨_, hd⟩ := Λ.exists_match
  exact hd.isBasis.isML'

lemma mark_valid (g b : GL ι ℚ_[p]) : (Λ.mark g b).Valid :=
  ⟨(Λ.atP g).isML, Λ.mark_surjective g b⟩

lemma directMark_valid (b : GL ι ℚ_[p]) : (Λ.directMark b).Valid := by
  rw [directMark_eq]
  exact Λ.mark_valid ..

@[simp] lemma logVol_std : (std ι).logVol = 0 := by simp [logVol]

lemma det_lin {K : Type*} [CommRing K] (g : GL ι K) : (lin g).det = g.det :=
  Units.ext (by
    rw [LinearEquiv.coe_det]
    rw [show (lin g).toLinearMap = toLin' g.val from LinearMap.ext fun _ ↦ rfl]
    exact LinearMap.det_toLin' _)

lemma log_vol : log Λ.ml.vol = Λ.logVol := by
  obtain ⟨d, hd⟩ := Λ.exists_match
  rw [hd.isBasis.vol, det_lin, hd.logVol]
  simp [ld]

lemma log_card_rel {g b : GL ι ℚ_[p]} (h : lat b ≤ lat g) :
    log (Nat.card (Rel g b)) = ld g - ld b := by
  have hv := ((std ι).mark_valid g b).vol_J0
  rw [mark_J0 _ h, mark_J] at hv
  have := congrArg log hv
  change _ = log (Nat.card (Rel g b) * _) at this
  rw [log_mul (by exact_mod_cast Nat.card_pos.ne') (IsML.vol_pos _).ne',
      log_vol, log_vol, logVol_atP, logVol_atP] at this
  linarith

end OAI.NumberTheory.Langlands.LatticeModifications.Period
