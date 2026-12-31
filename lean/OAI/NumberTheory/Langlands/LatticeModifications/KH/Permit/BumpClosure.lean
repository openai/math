module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Bump
import OAI.NumberTheory.Langlands.LatticeModifications.KH.BumpProof
import OAI.NumberTheory.Langlands.LatticeModifications.SprintClosure

/-! # Bump activation -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH

open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}

theorem Permit.bump [Serre.Available.{0}]
    {D : Daylight S} {c : Census} (P : Permit D c h) : Bump D h := by
  have := sprintKit
  exact fun _ _ _ v => P.working_bump v

end OAI.NumberTheory.Langlands.LatticeModifications.KH
