module

public import OAI.NumberTheory.Langlands.LatticeModifications.Universal
public import OAI.NumberTheory.Langlands.LatticeModifications.Panel
public import OAI.NumberTheory.Langlands.AG.QC.Free
public import OAI.NumberTheory.Langlands.AG.Op.Bind
public import OAI.NumberTheory.Langlands.AG.Cohomology

/-! # Removing the residue bundles on a return atlas -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p] [PerfectRing k p]
  (n : ℕ) (E : Type) [BM (Space k)] [Biv (Space k)]

class Drape : Prop where
  free {σ : Equiv.Perm E} {w : List (Step n E)} {X : Space k} {l : ℕ∞} (hl : 0 < l)
      (f : X ⟶ uAtlas p k σ w l) :
    ∃ (Y : Space k) (g : Y ⟶ X), Function.Injective (A.pull g) ∧
      (∀ e, Nonempty ((QC.pull (g ≫ f ≫ returnLeg.base ..)).obj (latSpace.red p k n e) ≅
        QC.free Y (Fin n))) ∧
      (∀ e, Nonempty ((QC.pull (g ≫ f ≫ returnLeg.path .. ≫ chain.src ..)).obj
        (latSpace.red p k n e) ≅ QC.free Y (Fin n)))

end OAI.NumberTheory.Langlands.LatticeModifications
