module

public import OAI.NumberTheory.Transcendence.Exponential.Peak.Defs
public import OAI.NumberTheory.Transcendence.Curves.Integrals.Frame

/-!
# Peak path presentations

Assembly target: for every set of primes, the systems of a peak datum
are path-generated over some finite extension.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Exponential

open Curves Drive

variable {K : IntermediateField ℚ ℂ} [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P : Peak K ι} {V : Vertex K ι}

class PeakPath : Prop where
  lambda {K : IntermediateField ℚ ℂ} [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : Peak K ι} {V : Vertex K ι} :
    P.IsLambda V → ∀ S, PotentialPathGenerated (V.sys S)
  letter {K : IntermediateField ℚ ℂ} [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : Peak K ι} {V : Vertex K ι} :
    P.IsLetter V → ∀ S, PotentialPathGenerated (V.sys S)

variable [PeakPath]

lemma Peak.IsLambda.potential (h : P.IsLambda V) (S) :
    PotentialPathGenerated (V.sys S) :=
  PeakPath.lambda h S

lemma Peak.IsLetter.potential (h : P.IsLetter V) (S) :
    PotentialPathGenerated (V.sys S) :=
  PeakPath.letter h S

end OAI.NumberTheory.Transcendence.Exponential
