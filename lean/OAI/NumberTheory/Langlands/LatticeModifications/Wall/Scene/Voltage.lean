module

public import OAI.NumberTheory.Langlands.LatticeModifications.MerEdge
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Harbor

/-!
# Arc voltage
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F} {Q : Osc F}

def MerTune.voltage (x : C.MerTune F.osc) (i : S.Panel) : ℝ :=
  ((S.profile i.1).step i.2).voltage (C.tag i) (x.tail i)

namespace Path

open AlgebraicGeometry.Langlands

variable {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]

def voltage (x : C.Path A) (i : S.Panel) (z : A →ₐ[F.K] F.K) : ℝ :=
  (x.evalTune z).voltage i

variable {B : Type} [NormedCommRing B] [NormedAlgebra F.K B] [IsUltrametricDist B]
  [CompleteSpace B] [Affinoid F.K B] [Nontrivial B]

@[simp] lemma voltage_map (x : C.Path A) (f : A →ₐ[F.K] B) (i) (z) :
    (x.map f).voltage i z = x.voltage i (z.comp f) := by
  rw [voltage, evalTune_map]; rfl

end Path
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
