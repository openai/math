module

public import OAI.NumberTheory.Langlands.ScoreLaw
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Panel
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Initial
public import OAI.ArithmeticGeometry.Langlands.Marker.Tag

/-!
# Basic panel laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure

open ArithmeticIntersections ProbabilityTheory

namespace Panel

open ArithmeticGeometry.Langlands

variable {R : Arith} [R.Coherent] {S : OpenSubgroup (AbsGal ℚ)} (P : Panel R S)

/-- Basic panel laws, including archimedean chord test. -/
structure Basic : Prop where
  neutral : P.E.Neutral
  unit : P.E.rank = 1
  clear g t : P.E.Clear ((P.raw g).ge t)
  law g : (P.raw g).law = gaussianReal 0 1
  chord {c} : Probe.Chord c → ∀ g, 0 ≤ (P.raw g).pair (P.raw (c*g))

variable {ι : Type} [Fintype ι] {L : Type} [NontriviallyNormedField L] [LocalFld L]
  [IsUltrametricDist L]

/-- Depends only on the tag. -/
def ByTag (mark : S → Marker ι L) (n : ℕ) : Prop :=
  ∀ {g h}, (mark g).tag n = (mark h).tag n → P.raw g = P.raw h

end Panel
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
