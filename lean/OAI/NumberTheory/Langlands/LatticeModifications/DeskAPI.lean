module

public import OAI.NumberTheory.Langlands.LatticeModifications.DeskPractice
import OAI.NumberTheory.Langlands.PortraitSpend

/-!
# Provisioning the scanner-pricing API
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

variable [GenericKit.{0}] [ResidueKit.{0}]

theorem Rates.returns (C : Ac.{0}) [Abel C] [TauDepth C]
    [Measured C] [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
    [Subsingleton (Eval C)] : Rates.Returns C := by
  intro _ _ _ _ _ a g _ I s _ _ _ k
  exact a.spend g I s k

open Rates

theorem DeskAPI.proved [VelocityKit.{0}] [BT.AptAPI.{0}] [TangentAPI.{0,0}] : DeskAPI where
  ready := by
    refine brashM.mono ?_
    intro m hm _ _ _ C _ _ _ _ _ _ _ q h
    have := h.scalar
    exact ⟨h.cashier_of_returns (returns C) hm, h.merchant_of_returns (returns C) hm⟩

end OAI.NumberTheory.Langlands.LatticeModifications
