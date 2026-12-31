module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedOrientation
public import OAI.NumberTheory.Langlands.AG.FrameMass
public import OAI.NumberTheory.Langlands.LatticeModifications.J.Congruence
public import Mathlib.GroupTheory.Index

/-!
# Integration normalization
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space uBranch

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type} {σ : Equiv.Perm E} {w : List (Step n E)}
  {X Y : Space k}

variable [BM (Space k)] [Biv (Space k)] [JetOrientation p k n E]
  [MarkerOrientation p k n E]

variable (p k n σ)

def J.levelIndex (t : ℕ) : ℕ :=
  (J.congruence p k n σ t).relIndex (J.unit ..)

variable (E) in
class MarkerIntegralAPI : Prop where
  clutch (σ : Equiv.Perm E) (w : List (Step n E)) (l : ℕ) :
    FiberHomotopy (latSpace.stdHom ..) (pb.snd ..)
      (returnLeg.orientDrop w l (latSpace.F p k n 1 σ) (𝟙 _))
  point {σ : Equiv.Perm E} {w : List (Step n E)} {a t l : ℕ}
    (r : MarkRange w a t l) {x : pt k ⟶ marked p k σ w}
    (hx : marked.MapsBounded x a) :
    HasFiberMass (latSpace.stdHom ..) (pb.snd ..)
      (returnLeg.orientDrop w l (latSpace.F p k n 1 σ) (𝟙 _))
      (project t l x) (orient t l x) (J.levelIndex p k n σ t)

end OAI.NumberTheory.Langlands.LatticeModifications
