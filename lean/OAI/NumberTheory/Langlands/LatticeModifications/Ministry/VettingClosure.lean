module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Vetting
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.Star
public import OAI.CategoryTheory.Langlands.WindowTensor
public import OAI.NumberTheory.Langlands.Velocity
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Ink
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.WovenClosure

/-!
# Vetting closure
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open CategoryTheory.Langlands

open scoped Ac

variable {p : Nat.Primes} [GenericKit.{0}] [VelocityKit.{0}]
  {L : LabelKit} {R : RateAtlas L} {H : Fleet R p}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
  [StarTensor C] [WindowTensor C] [Subsingleton (Eval C)]
  {D : Vox R p C}

theorem vetting (rig : H.Rigorous) (h : H.has D) : Vetting H D := by
  let := Dust.chartKit
  exact Vetting.holds rig h

end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
