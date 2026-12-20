module

public import OAI.NumberTheory.RankCircuits.LT.Arch.Law
import OAI.NumberTheory.RankCircuits.LT.Arch.Refraction
import OAI.NumberTheory.RankCircuits.LT.Arch.Synchrony

/-!
# Archimedean matching and annihilation laws, proved

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT


namespace Arch

theorem law : Law where
  match_nonsplit := match_nonsplit
  annihilate _ ac _ _ gf ge _ aux := Chimes.synchronize aux ac gf ge

end Arch
end OAI.NumberTheory.RankCircuits.LT
