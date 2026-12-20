module

public import OAI.NumberTheory.ShaAV.Seed.Request
public import OAI.NumberTheory.ShaAV.NN.Theory
public import OAI.NumberTheory.ShaAV.Torus.API
public import OAI.NumberTheory.ShaAV.Smooth.Arc
public import OAI.NumberTheory.ShaAV.Disc.Defs

import OAI.NumberTheory.ShaFiniteness.Pad.Global
import OAI.NumberTheory.ShaAV.AG.CI
import OAI.NumberTheory.ShaAV.Polar.Proof
import OAI.NumberTheory.ShaAV.Mark.Proof
import OAI.NumberTheory.ShaAV.Taylor.PacketProof
import OAI.NumberTheory.ShaAV.Seed.Volume.Theory
import OAI.NumberTheory.ShaAV.Seed.Inner.PatchProof
import OAI.NumberTheory.ShaAV.Seed.Inner.MajorityProof
import OAI.NumberTheory.ShaAV.Seed.Index
import OAI.NumberTheory.ShaAV.Seed.Span
import OAI.NumberTheory.ShaAV.Seed.Small.Proof
import OAI.NumberTheory.ShaAV.Seed.Trap.Main
import OAI.NumberTheory.ShaAV.Seed.Auxiliary.Main
import OAI.NumberTheory.ShaAV.Seed.Proof


namespace SAV

public theorem stageTwo [NNData] [NNTheory] [MetricKit] [TorusKit] [SmoothKit] [DiscKit] :
    Approximation := by
  letI := OAI.NumberTheory.ShaFiniteness.pads
  letI := Inner.patchKit
  letI := Inner.majorityKit
  letI := indexTheory
  letI := Span.api
  letI := SeedSmall.theory
  exact approximation

end SAV
