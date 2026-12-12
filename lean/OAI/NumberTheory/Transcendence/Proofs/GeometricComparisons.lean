module

public import OAI.NumberTheory.Transcendence.Geo.An.ChowSpec
public import OAI.NumberTheory.Transcendence.Geo.An.ConnectivitySpec
public import OAI.NumberTheory.Transcendence.Geo.Limit.BasicFacts
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
import OAI.NumberTheory.Transcendence.Geo.An.Graph
import OAI.NumberTheory.Transcendence.Geo.Limit.Approximation

/-! # Geometric Comparisons -/

public section

theorem OAI.NumberTheory.Transcendence.Spread.BasicFacts.assembled.{«u»} :
    OAI.NumberTheory.Transcendence.Spread.BasicFacts.{«u»} :=
  @OAI.NumberTheory.Transcendence.Spread.BasicFacts.assemblyStep.{«u»}

theorem OAI.NumberTheory.Transcendence.Analytic.Connectivity.assembled :
    OAI.NumberTheory.Transcendence.Analytic.Connectivity :=
  @OAI.NumberTheory.Transcendence.Analytic.Connectivity.assemblyStep

theorem OAI.NumberTheory.Transcendence.Analytic.ExtendContinuous.assembled :
    OAI.NumberTheory.Transcendence.Analytic.ExtendContinuous :=
  @OAI.NumberTheory.Transcendence.Analytic.ExtendContinuous.assemblyStep
