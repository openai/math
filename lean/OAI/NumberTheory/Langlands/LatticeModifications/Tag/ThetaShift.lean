module

public import OAI.NumberTheory.Langlands.LatticeModifications.MerShift
public import OAI.NumberTheory.Langlands.Witt.Untilt.UntiltClosed

/-!
# Evaluation shifts and lifts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tag

open _root_.OAI.NumberTheory.Langlands.Witt

variable {n p : ℕ} {E : Type} [Fact p.Prime]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharP K p] [PerfectRing K p]

local notation "A" => WittVector p (unitBall K)
local notation "R" => Witt.Frame p K
local notation "B" => WB p K
local notation "M" => MF p K

variable [IsAlgClosed K] (t : Tag p K)

lemma exists_theta_teich (y : Untilt t.primitive) :
    ∃ z : K, t.theta (WB.teich p z) = y := by
  obtain ⟨a,ha⟩ := NormedField.exists_lt_norm K ‖y‖
  have hp := (norm_nonneg y).trans_lt ha
  obtain ⟨z,hz⟩ := Untilt.exists_eval_teichmuller t.primitive
    ⟨y / t.theta (WB.teich p a), by
      rw [mem_unitBall,norm_div,norm_theta_teich,div_le_one hp]; exact ha.le⟩
  have hn : t.theta (WB.teich p a) ≠ 0 := by rwa [← norm_pos_iff,norm_theta_teich]
  refine ⟨z * a, ?_⟩
  rw [map_mul,map_mul,← WB.of_teichmuller,theta_of,hz]
  exact div_mul_cancel₀ _ hn

lemma norm_theta_F (i : ℤ) (x : B) :
    ‖(t.F i).theta ((WB.frob ^ i) x)‖ = ‖t.theta x‖ ^ ((p : ℝ)^i) := by
  obtain ⟨z,hz⟩ := t.exists_theta_teich (t.theta x)
  have hd : t.mer ∣ x - WB.teich p z := (t.theta_eq_zero _).mp (by rw [map_sub,hz,sub_self])
  have hd' := map_dvd (WB.frob ^ i) hd
  rw [mer_F] at hd'
  have h := ((t.F i).theta_eq_zero _).mpr hd'

  rw [map_sub,map_sub,sub_eq_zero] at h
  rw [h, ← hz, WB.frob_zpow_teich, norm_theta_teich, norm_theta_teich]
  simpa [WB.frob_zpow_teich] using WB.norm_frob_zpow i (WB.teich p z)

end OAI.NumberTheory.Langlands.LatticeModifications.Tag
