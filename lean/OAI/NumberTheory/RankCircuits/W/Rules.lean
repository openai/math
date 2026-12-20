module

public import OAI.NumberTheory.RankCircuits.W.Carry
public import OAI.NumberTheory.RankCircuits.W.Quiet
public import OAI.NumberTheory.RankCircuits.W.Transport
public import OAI.NumberTheory.RankCircuits.W.Tag

public section

namespace OAI.NumberTheory.RankCircuits.Spectrum

namespace World

theorem worldRules (S : Scene) (p : Nat.Primes) : Rules S p where
  accepts _ _ _ _ _ := hit_accepts
  hit_mono h := Hit.lower h
  hit_free _ _ _ _ _ := hit_of_deep (W.deep_nonpos le_rfl)
  shift_hit h := Shift.carry_hit h
  shift_carries := Shift.carry
  carries_closed := carries_closure
  digit := digit_readout
  quiet_hit _ _ := QuietThrough.hit
  quiet_residue := quiet_residue_tuple
  quiet_mod := quiet_residue_Cp

end World

theorem wapi_of_prism [PrismAPI] : WAPI where
  rules := World.worldRules
  tagRules _ _ := World.tagRules

end OAI.NumberTheory.RankCircuits.Spectrum
