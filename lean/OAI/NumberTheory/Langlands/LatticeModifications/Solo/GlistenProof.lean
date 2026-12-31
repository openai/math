module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Glistens.Glisten
public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway.BrightProof
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Retrolaw.Seed
public import OAI.NumberTheory.Langlands.Transverse.BaseStrongOpAPI.StrongOpAPI
public import OAI.NumberTheory.Langlands.Transverse.BaseTailsAPI.BaseTails
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Retrolaw.Boost
import OAI.NumberTheory.Langlands.Transverse.Tails.TailsOp
import OAI.NumberTheory.Langlands.UniversalTransverse.ScaleLength

/-!
# Brightness in the actual arithmetic world

From transverse compression, any wire realization preserving mass
preserves length and is exact; transport seed and batteries as in
`Retrolaw`. This gives the law kit of `Hallway.bright_of_attained`.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Pair.Illum

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [Reamp.{0}]
  (W : Palace S)

open ArithmeticShtukas.Retrolaw Transverse

variable [Stock.Ensemble] [Law.PortCriterion] [Law.JoinAPI] [Law.CoupleAPI] [Law.AttainAPI]
variable [SeedLaw] [BaseStrongOpAPI] [BaseTailsAPI]

public theorem glistens [W.B.Valid] : Glistens W := by
  have n := SeedLaw.lengths W.B
  have s := SeedLaw.seed W.B
  have l (x : Seat W) (h : x.sys.mass = len W.B.R.N) (X : W.B.R.N.op) :
      len _ (x.dress.m.wire X) = len W.B.R.N.op X :=
    (x.dress.m.len_eq X).trans
      ((x.sys.mass_op X.unop).trans (congrFun h X.unop))
  refine ⟨n, ?_, ?_, ?_⟩
  · intro x h
    refine ⟨fun z hz => ?_⟩
    obtain ⟨X, e⟩ := AllLengths.exists_len (C := W.B.R.N.op) z hz
    exact ⟨x.dress.m.wire X, (l x h X).trans e⟩
  · intro x h e
    exact ⟨l x h, Law.JoinAPI.join s, x.dress.console.rote _ e⟩
  · intro x h a
    have t : Strong (len W.B.R.N.op) := BaseStrongOpAPI.strong W.B
    have r := stocked x.dress.m (t.universal.scales_of_length (l x h))
      t (BaseTailsAPI.tails W.B).op s
    have := r.allLengths
    exact ⟨W.hall.bright_of_attained x.dress r.hasSeed r.batteryRich r.compresses,
      ⟨_, r.hasSeed⟩, r.batteryRich⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
