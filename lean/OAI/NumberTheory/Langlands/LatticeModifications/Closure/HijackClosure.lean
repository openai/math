module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hijack.Radio
import OAI.NumberTheory.Langlands.LatticeModifications.Hijack.Broadcast
import OAI.NumberTheory.Langlands.LatticeModifications.Hijack.Laminate
import OAI.NumberTheory.Langlands.LatticeModifications.Hijack.Market
import OAI.NumberTheory.Langlands.LatticeModifications.TradeLawProof
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Anvil.AnvilAhead
import OAI.NumberTheory.Langlands.LatticeModifications.HaveKinematics
import OAI.NumberTheory.Langlands.LatticeModifications.RepClosed
import OAI.NumberTheory.Langlands.LatticeModifications.BridgeClosed
import OAI.NumberTheory.Langlands.LatticeModifications.LieClosed
import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.ShellClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Closure
import OAI.NumberTheory.Langlands.Digit.Closure
import OAI.NumberTheory.Langlands.Fr.FramedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Site.SoloBox

/-!
# Closure of the hijacking law
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure

attribute [local instance]
  haveRep haveBridge haveOkLie haveKinematics
  ShellProof.warpSharpAPI ShellProof.shellBaseAPI ShellProof.shellAPI
  Compression.Closure.spliceAPI ShellProof.ripeAPI Digit.api Fr.api

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}

public theorem hijack (l : S.Scope p) (t : Tuner) : Hijack.Law l t := by
  have solo : Hijack.Solo l := by
    intro q s x y e d hd t j ht f near _ b col
    exact x.see_reading y e hd ht near col
  have field := Hijack.fieldAPI solo FieldSetup.Scope.Quake.Anvil.ahead
  have := Hijack.offerAPI p
  intro _
  exact Hijack.law (l := l) (HaveOkLie.law S) (eventually_dryTrades t S.chassis)

end OAI.NumberTheory.Langlands.LatticeModifications.Closure
