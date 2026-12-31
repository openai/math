module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Camera
public import OAI.NumberTheory.Langlands.Active.Rote
public import OAI.NumberTheory.Langlands.Law.Join
/-! # Guest activations -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open DG
variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I}
variable {O : Objective (f.years I) U F m}



variable {g : Focus O} {e : Spool f U}
variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]

abbrev Camera.invite (k : Camera e g) (j : TFun N f.H) :=
  k.showpiece.action.restrict (j.seq (U.rankedDiagT f.H))

/-- Coefficient conditions for lighting through the smaller action. -/
structure Greeting (j : TFun N f.H) : Prop where
  len (x) : Langlands.len f.H (j x) = Langlands.len N x
  join : Law.JoinPrinciple N
  rote : f.W.A.Rote j

def Lively (g : Focus O) : Prop :=
  ∀ {N : Ac.{0}} [Tensor N] [Abel N] [Measured N] [TensorMeasured N] [AllLengths N]
    {j : TFun N f.H}, Greeting j → ∀ {e : Spool f U} (k : Camera e g),
    Calibration.Regular (k.invite j) ∧
      ∀ z ∈ O.L.tube, Calibration.Lit (k.invite j) (O.venue.P.price z)


end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
