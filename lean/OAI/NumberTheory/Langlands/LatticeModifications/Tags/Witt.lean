module

public import OAI.NumberTheory.Langlands.LatticeModifications.TagsString
public import OAI.NumberTheory.Langlands.Witt.Frame.FrameMap

/-! # Tag systems on Witt frames -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tags

variable {n p : ℕ} {E : Type} {P : Profile n E} [Fact p.Prime]
  {K : Type} [NormedCommRing K] [IsUltrametricDist K] [NormOneClass K]
  [NormPowClass K] [CharP K p] [PerfectRing K p]

local notation "A" => WittVector p (unitBall K)
local notation "R" => Witt.Frame p K

variable (P) in
/-- Witt frames and Frobenius, with any tags invertible there. -/
def witt (π : E ≃ E) (z : P.Panel → A)
    (hz : ∀ i, IsUnit (algebraMap A R (z i))) : Tags P A R where
  perm := π
  frobA := Witt.frob.toRingHom
  frob := Witt.Frame.frob.toRingHom
  frob_algebraMap := Witt.Frame.frob_algebraMap
  tag := z
  unit := hz

variable (p K) in
/-- Frame depth filtration in natural-log units. -/
abbrev depth (s : ℝ) : Ideal R :=
  Witt.Frame.ideal p K (s / Real.log p)

variable (p K) in
/-- Depth filtration on integral coefficients, in natural-log units. -/
abbrev integralDepth (s : ℝ) : Ideal A :=
  Witt.bracket p K (s / Real.log p)

lemma comap_depth (s : ℝ) :
    (depth p K s).comap (algebraMap A R) = integralDepth p K s :=
  Witt.Frame.comap_ideal _

end OAI.NumberTheory.Langlands.LatticeModifications.Tags
