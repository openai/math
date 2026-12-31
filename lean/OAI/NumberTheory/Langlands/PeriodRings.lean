module

public import OAI.NumberTheory.Langlands.QpBar
public import Mathlib.Algebra.Algebra.Tower

/-!
# p-adic period-ring data

This file exposes just the carriers, instances and basic operations of
the period rings used in Papers 7, 8 and 9. In order not to require
expensive constructions (or hypotheses on such constructions) at the
site of definitions such as *de Rham* or *geometric*, this data is
abstracted via a global parameter `[PeriodRings]`. Further APIs and
construction of the actual rings are separate.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

/-- The data of `BdRPlus` and `BdR`. -/
structure DRData (p : ℕ) [Fact p.Prime] where
  plus : Type
  [plus_ring : CommRing plus]
  [plus_alg : Algebra ℚ_[p] plus]
  [plus_alg_bar : Algebra (QpBar p) plus]
  [plus_tower : IsScalarTower ℚ_[p] (QpBar p) plus]
  [plus_act : MulSemiringAction (Gp p) plus]
  [plus_comm : SMulCommClass (Gp p) ℚ_[p] plus]
  plus_t : plus
  dr : Type
  [dr_field : Field dr]
  [dr_alg : Algebra ℚ_[p] dr]
  [dr_alg_bar : Algebra (QpBar p) dr]
  [dr_tower : IsScalarTower ℚ_[p] (QpBar p) dr]
  [dr_act : MulSemiringAction (Gp p) dr]
  [dr_comm : SMulCommClass (Gp p) ℚ_[p] dr]
  [dr_alg_plus : Algebra plus dr]
  [dr_tower_plus : IsScalarTower ℚ_[p] plus dr]
  [dr_tower_plus_bar : IsScalarTower (QpBar p) plus dr]

namespace DRData
attribute [instance] plus_ring plus_alg plus_alg_bar plus_tower plus_act plus_comm
  dr_field dr_alg dr_alg_bar dr_tower dr_act dr_comm dr_alg_plus dr_tower_plus dr_tower_plus_bar
end DRData

/-- Further data of `BCris` and `BSt`. -/
structure PeriodData (p : ℕ) [Fact p.Prime] extends DRData p where
  cris : Type
  [cris_ring : CommRing cris]
  [cris_alg : Algebra ℚ_[p] cris]
  [cris_act : MulSemiringAction (Gp p) cris]
  [cris_comm : SMulCommClass (Gp p) ℚ_[p] cris]
  cris_t : cris
  cris_phi : cris ≃ₐ[ℚ_[p]] cris
  st : Type
  [st_ring : CommRing st]
  [st_alg : Algebra ℚ_[p] st]
  [st_act : MulSemiringAction (Gp p) st]
  [st_comm : SMulCommClass (Gp p) ℚ_[p] st]
  st_phi : st ≃ₐ[ℚ_[p]] st
  st_z : st
  st_N : st →ₗ[ℚ_[p]] st
  [st_alg_cris : Algebra cris st]
  [st_tower_cris : IsScalarTower ℚ_[p] cris st]
  [dr_alg_st : Algebra st dr]
  [dr_alg_cris : Algebra cris dr]
  [dr_tower_st : IsScalarTower ℚ_[p] st dr]
  [dr_tower_cris : IsScalarTower ℚ_[p] cris dr]
  [dr_tower_cris_st : IsScalarTower cris st dr]

namespace PeriodData
attribute [instance] cris_ring cris_alg cris_act cris_comm st_ring st_alg st_act st_comm
  st_alg_cris st_tower_cris dr_alg_st dr_alg_cris dr_tower_st dr_tower_cris dr_tower_cris_st
end PeriodData

/-- Global data parameter abstracting the construction at each prime. -/
class PeriodRings where
  data (p : ℕ) [Fact p.Prime] : PeriodData p

variable [PeriodRings] (p : ℕ) [Fact p.Prime]

/-- The de Rham period ring, integral part. -/
abbrev BdRPlus : Type := (PeriodRings.data p).plus

/-- The de Rham period field. -/
abbrev BdR : Type := (PeriodRings.data p).dr

/-- The crystalline period ring. For convenience we use the
“smaller” version inside the classical crystalline period ring:
in FF notation, the all-annuli plus ring with `t` inverted. -/
abbrev BCris : Type := (PeriodRings.data p).cris

/-- The semistable period ring (same convention as `BCris`). -/
abbrev BSt : Type := (PeriodRings.data p).st

def BdRPlus.t : BdRPlus p := (PeriodRings.data p).plus_t

def BdR.t : BdR p := algebraMap _ _ (BdRPlus.t p)

def BCris.t : BCris p := (PeriodRings.data p).cris_t

def BCris.phi : BCris p ≃ₐ[ℚ_[p]] BCris p := (PeriodRings.data p).cris_phi

def BSt.t : BSt p := algebraMap _ _ (BCris.t p)

def BSt.z : BSt p := (PeriodRings.data p).st_z

def BSt.phi : BSt p ≃ₐ[ℚ_[p]] BSt p := (PeriodRings.data p).st_phi

/-- Ring monodromy, `-d/dz`. -/
def BSt.N : BSt p →ₗ[ℚ_[p]] BSt p := (PeriodRings.data p).st_N

end OAI.NumberTheory.Langlands
