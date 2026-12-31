module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Cashier
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Book
public import OAI.NumberTheory.Langlands.BUP.Map

/-!
# Check across sample
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene

open CategoryTheory DG Lab Filter
open Catalog (family)

variable {ι κ I : Type} {L : Lab ι} {M : Lab κ}

/-- Naturality criterion for a comparison of tickets across vertical
sampling arrows. -/
def CheckAcrossSample (A : Scene L) (m : Seal.Mode) {D : DGCat.{0}} (g : A.seed.Rep D.Obj)
    (U : UFrame I) (B : I → Scene L) (n : Seal.Mode)
    (W : I → Venue M) (g' : ∀ i, (B i).seed.Rep (W i).C.Obj)
    (f : (A.sec m).C ⟶ (family U (fun i => (B i).sec n)).book.C)
    (F : D ⟶ (family U W).book.C) : Prop :=
  ∀ (V : I → Venue L), (family U V).bup.Valid →
    ∀ (h : ∀ i, (W i).C ⟶ (V i).C) (k : ∀ i, ((B i).sec n).C ⟶ (V i).C) {H K},
    (family U W).bup.Via (family U V).bup id h H →
    (family U (fun i => (B i).sec n)).bup.Via (family U V).bup id k K →
    (∀ᶠ i in U.f, Nonempty (((B i).gen n).post (k i).h ≅ (g' i).post (h i).h)) →
    A.Check m (family U V).book (g.post (F ≫ H).h) (f ≫ K)

end OAI.NumberTheory.Langlands.LatticeModifications.Scene
