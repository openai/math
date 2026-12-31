module

public import OAI.NumberTheory.Langlands.LatticeModifications.Agency
public import OAI.NumberTheory.Langlands.LatticeModifications.DeskLaw
import OAI.NumberTheory.Langlands.LatticeModifications.DeskAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.AgencyProof
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.ArithmeticGeometry.Langlands.TangentClosure
import OAI.CategoryTheory.Langlands.Kits
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.ShellClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.MixerClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.NarrowClosure

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Close

open ArithmeticGeometry.Langlands CategoryTheory.Langlands

open Compression _root_.Filter

attribute [local instance] tangentAPI

public theorem deskAPI [GenericKit.{0}] [VelocityKit.{0}] [ResidueKit.{0}] :
    DeskAPI := by
  exact DeskAPI.proved

attribute [local instance]
  residueKit ShellProof.shellAPI ShellProof.ripeAPI mixerAPI narrowAPI
  Compression.Closure.spliceAPI Compression.Closure.thermalAPI
  Compression.Closure.thermalNaturalAPI

public theorem shops [GenericKit.{0}] [VelocityKit.{0}]
    {K : LabelKit} {A : RateAtlas K} {p : Nat.Primes} {f : Fleet A p}
    (hf : f.Rigorous) : ∀ᶠ m in comap Micro.M atTop, f.Shops m := by
  have := deskAPI
  exact hf.shops

public theorem agencyAPI [GenericKit.{0}] [VelocityKit.{0}] :
    AgencyAPI := by
  exact Rates.agencyAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Close
