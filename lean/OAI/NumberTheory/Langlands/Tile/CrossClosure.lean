module

public import OAI.NumberTheory.Langlands.Tile.Twin
import OAI.NumberTheory.Langlands.Tile.CrossProof
import OAI.NumberTheory.Langlands.TwinProof
import OAI.ArithmeticGeometry.Langlands.TwoChainClosure

public section

namespace OAI.NumberTheory.Langlands.Tile

open ArithmeticGeometry.Langlands

universe u

theorem cross_estimate : ∃ C, 0 < C ∧ Cross.{u} C :=
  cross_of_twoChain twoChainPages

theorem twin_estimate : ∃ C, 0 < C ∧ Twin.{u} C :=
  twin_of_twoChain twoChainPages

end OAI.NumberTheory.Langlands.Tile
