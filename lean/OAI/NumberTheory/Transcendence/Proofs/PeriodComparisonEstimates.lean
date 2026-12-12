module

public import OAI.NumberTheory.Transcendence.Arith.CFT.NormCharacter
public import OAI.NumberTheory.Transcendence.Arith.CFT.Spec
public import OAI.NumberTheory.Transcendence.Arith.CFT.SpecNorm
public import OAI.NumberTheory.Transcendence.Arith.CFT.SpecUpper
public import OAI.NumberTheory.Transcendence.Arith.Local.Defs
public import OAI.NumberTheory.Transcendence.Arith.Thesis.L
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.QGalois
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Weighted
import OAI.NumberTheory.Transcendence.Arith.CFT.Lower
import OAI.NumberTheory.Transcendence.Arith.CFT.Reciprocity
import OAI.NumberTheory.Transcendence.Arith.Cyclo.Auxiliary
import OAI.NumberTheory.Transcendence.Arith.Prime.Chebotarev
import OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveGalois
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.WeightedProof

/-! # Period Comparison Estimates -/

public section

theorem OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory.assembled.{«u»} :
    OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory.{«u»} :=
  @OAI.NumberTheory.Transcendence.Arith.Thesis.assemblyStepLTheory.{«u»}

theorem OAI.NumberTheory.Transcendence.Arith.CFT.NormBound.assembled :
    OAI.NumberTheory.Transcendence.Arith.CFT.NormBound :=
  @OAI.NumberTheory.Transcendence.Arith.CFT.NormBound.assemblyStep

theorem OAI.NumberTheory.Transcendence.Arith.CFT.UpperNorm.assembled :
    OAI.NumberTheory.Transcendence.Arith.CFT.UpperNorm :=
  @OAI.NumberTheory.Transcendence.Arith.CFT.UpperNorm.assemblyStep
    (@OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory.assembled.{0})

theorem OAI.NumberTheory.Transcendence.Arith.CFT.Descent.Counts.assembled :
    OAI.NumberTheory.Transcendence.Arith.CFT.Descent.Counts :=
  @OAI.NumberTheory.Transcendence.Arith.CFT.Descent.Counts.assemblyStep
    (@OAI.NumberTheory.Transcendence.Arith.CFT.NormBound.assembled)
    (@OAI.NumberTheory.Transcendence.Arith.CFT.UpperNorm.assembled)

theorem OAI.NumberTheory.Transcendence.Arith.CFT.CycloAux.assembled :
    OAI.NumberTheory.Transcendence.Arith.CFT.CycloAux :=
  @OAI.NumberTheory.Transcendence.Arith.CFT.CycloAux.assemblyStep

theorem OAI.NumberTheory.Transcendence.Arith.CFT.Reciprocity.assembled :
    OAI.NumberTheory.Transcendence.Arith.CFT.Reciprocity :=
  @OAI.NumberTheory.Transcendence.Arith.CFT.Reciprocity.assemblyStep
    (@OAI.NumberTheory.Transcendence.Arith.CFT.Descent.Counts.assembled)
    (@OAI.NumberTheory.Transcendence.Arith.CFT.CycloAux.assembled)

theorem OAI.NumberTheory.Transcendence.Arith.Local.FrobeniusDensity.assembled :
    OAI.NumberTheory.Transcendence.Arith.Local.FrobeniusDensity :=
  @OAI.NumberTheory.Transcendence.Arith.Local.FrobeniusDensity.assemblyStep
    (@OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory.assembled.{0})
    (@OAI.NumberTheory.Transcendence.Arith.CFT.Reciprocity.assembled)

theorem OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Weighted.assembled :
    OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Weighted :=
  @OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Weighted.assemblyStep

theorem OAI.NumberTheory.Transcendence.MixedTate.Elliptic.QGalois.assembled :
    OAI.NumberTheory.Transcendence.MixedTate.Elliptic.QGalois :=
  @OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve.assemblyStepQGalois
    (@OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Weighted.assembled)
