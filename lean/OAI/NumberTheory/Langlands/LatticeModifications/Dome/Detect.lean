module

public import OAI.NumberTheory.Langlands.LatticeModifications.Universal
public import OAI.NumberTheory.Langlands.LatticeModifications.LatStandard
public import OAI.NumberTheory.Langlands.AG.Cohomology
public import OAI.NumberTheory.Langlands.AG.Op.Bind

/-! Detecting Chow cohomology on the framed locus -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p] [PerfectRing k p]
  (n : ℕ) (E : Type) [BM (Space k)] [Biv (Space k)]

class Dome : Prop where
  detect {σ : Equiv.Perm E} {w : List (Step n E)} {l : ℕ∞} (hl : 0 < l)
    {X : Space k} (f : X ⟶ uAtlas p k σ w l) (m : ℕ∞) {α β : A X}
    (h : ∀ (R : CommAlgCat.{0} k) [PerfectRing R p] (y : Spec R ⟶ X)
      (j : Spec R ⟶ isoJet p k n E m),
      j ≫ isoJet.src .. = (Spec R).toPt ≫ latSpace.stdHom .. →
      j ≫ isoJet.tgt .. = y ≫ f ≫ returnLeg.base .. →
      A.pull y α = A.pull y β) : α = β

end OAI.NumberTheory.Langlands.LatticeModifications
