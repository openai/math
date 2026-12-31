module

public import OAI.NumberTheory.Langlands.Transverse.Balance
public import OAI.NumberTheory.Langlands.WireSys.WireBasic
public import OAI.NumberTheory.Langlands.TensorMeasured
import OAI.NumberTheory.Langlands.RawPP.Length.LengthBipro
import OAI.NumberTheory.Langlands.WireSys.OfCategory

/-!
# Standard weightings
-/

public section

namespace OAI.NumberTheory.Langlands

open Transverse

variable {C : Ac.{0}} [Tensor C]

theorem WireSys.weighting (S : WireSys C) : Weighting S.mass where
  nonneg := S.mass_nonneg
  unit := S.mass_unit
  mul := S.mass_tensor
  bip := S.len.top_bip
  copies ι _ X := by
    have h := S.len.top_bipro (fun _ : ι => X)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    exact h

theorem Transverse.weighting_len (K : Ac.{0}) [Tensor K] [Abel K] [Measured K]
    [TensorMeasured K] : Weighting (len K) := by
  rw [← show (WireSys.ofCategory K).mass = (len K).toFun from
    funext (WireSys.mass_ofCategory K)]
  exact WireSys.weighting _

end OAI.NumberTheory.Langlands
