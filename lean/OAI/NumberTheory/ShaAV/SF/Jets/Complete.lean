module

public import OAI.NumberTheory.ShaAV.SF.Jets.MatrixKit
public import OAI.NumberTheory.ShaAV.SF.Jets.FiniteAPI
import OAI.NumberTheory.ShaAV.SF.Jets.PairBridge
import OAI.NumberTheory.ShaAV.SF.Jets.RamBridge
import OAI.NumberTheory.ShaAV.SF.Jets.Calibrate
import OAI.NumberTheory.ShaAV.SF.Jets.Packing


namespace OAI.NumberTheory.ShaFiniteness.Jets

variable {u : ParamV}

private lemma specs {D : ActDataV u} {s : ℝ} (W : WorkshopV D s) (F : Raw.Factory D.arena)
    {M : Type} (l : LayoutV u M) (S : SwitchV D.arena M) :
    SpecsV W F.arch l S (W.hub F l S) where
  eligible σ := W.eligible F l S (fun i => F.site_z S i σ) σ _
  onPool σ := W.onPool F l S (fun i => F.site_z S i σ) σ
  clears := W.clears F l S
  idle h σ := W.idle F l S σ (by simp [h])
  inactive σ h := W.idle F l S σ (fun i => S.z_off i σ h)
  ram _ hot w := W.ram F l S w hot
  atP σ := W.center_at F l S σ _ (fun i => F.site_z S i σ)
  bridge := W.bridge F l S

/-- From finite packets to all the matrices for simultaneous switches. -/
public theorem Raw.Theory.kit (D : ActDataV u) (h : Raw.Theory D.arena)
    (idle : ∀ M, ∃ S : SwitchV D.arena M, S.z = 0) :
    Nonempty (MatrixKitV D) := by
  obtain ⟨B⟩ := h.directory
  obtain ⟨J,hJ⟩ := B.calibration
  exact ⟨J,idle,fun W _ l S => ⟨_,specs W (B.factory J hJ) l S⟩⟩

end OAI.NumberTheory.ShaFiniteness.Jets
