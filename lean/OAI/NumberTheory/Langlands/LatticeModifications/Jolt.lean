module

public import OAI.NumberTheory.Langlands.LatticeModifications.TeichOrientation
public import OAI.NumberTheory.Langlands.AG.ChowChart
public import Mathlib.RingTheory.Valuation.ValuationRing

/-! A depth criterion for local degree. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {l : ℕ} {A : CommAlgCat.{0} k}

def teich.vector (x : teich p k n E l A) : Teich.Index n E l → A :=
  ((perfection.proj ..).app x).val.2

variable [ChowBM k] [Biv (Space k)] [Orientation k] [Good (pt k)]
variable (p k n E)

class JoltAPI : Prop where
  clean {l : ℕ} {X : Space k} {α : Op X.toPt} {d : ℤ}
      (ha : α.Strong d)
      (e : teich p k n E l ⟶ X) [IsIso e]
      (f : X ⟶ X)
      (ord : ∀ (A : CommAlgCat.{0} k) [IsDomain A] [ValuationRing A] [PerfectRing A p]
        (x y : teich p k n E l A),
        (∀ i, ¬ IsUnit (teich.vector x i)) →
        (e.app y = f.app (e.app x)) →
        ∀ b : A, ((∀ i, b ∣ teich.vector x i) ↔ (∀ i, b ∣ teich.vector y i))) :
    ChartAt f (teich.origin .. ≫ e) α α

end OAI.NumberTheory.Langlands.LatticeModifications
