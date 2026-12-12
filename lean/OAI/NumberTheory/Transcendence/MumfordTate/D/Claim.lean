module

public import OAI.NumberTheory.Transcendence.MumfordTate.D.Basic
public import OAI.NumberTheory.Transcendence.MumfordTate.D.Kernel
public import OAI.NumberTheory.Transcendence.MumfordTate.G.BaseDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.M.Measure

/-!
# Interface to paper 1 thm:D

A reduction of the theorem to the measurement theorem (and geometric input,
including descent). The assembly step proving this claim needs none of those;
the essential inputs for that step are only the §L archimedean bounds and §E
motion in their abstract measured-space forms. For applicability to actual
geometry we separately need the relevant measurement theorem and other inputs
for the geometric class.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.D

def Claim : Prop :=
  ∀ (geo : GeoPred) (t : Sys ⊥ Unit), GeoClosed geo →
    M.Measures geo t M.trivialAppend →
    AllKernel geo ∧ AllRigid geo ∧ AllThmD geo

end OAI.NumberTheory.Transcendence.MumfordTate.D
