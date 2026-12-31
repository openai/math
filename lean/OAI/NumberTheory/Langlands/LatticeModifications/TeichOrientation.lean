module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teich
public import OAI.NumberTheory.Langlands.AG.Space.Lift
public import OAI.NumberTheory.Langlands.AG.Orientation

/-! # Orientation of the digit chart -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.teich
open AG Space

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p]
    [PerfectRing k p] (n : ℕ) (E : Type) (l : ℕ)

def origin : pt k ⟶ teich p k n E l :=
  have : IsPerfect p (pt k) := ⟨fun _ => ⟨fun _ _ _ => rfl,fun _ => ⟨(),rfl⟩⟩⟩
  perfection.homLift p (Teich.origin ..)

@[reassoc]
lemma origin_proj : origin p k n E l ≫ perfection.proj .. = Teich.origin .. := rfl

variable [ChowBM k] [Biv (Space k)] [Orientation k]

open Classical in
def orient : Op (toPt (teich p k n E l)) :=
  if h : BEquiv (perfection.proj p (Teich.basic k n E l))
  then (flatOp (toPt _)).thenAs h.op rfl else 0

lemma orient_eq (h : BEquiv (perfection.proj p (Teich.basic k n E l))) :
    orient p k n E l = (flatOp (toPt _)).thenAs h.op rfl := by rw [orient, dite_eq_left h]; rfl

end OAI.NumberTheory.Langlands.LatticeModifications.teich
