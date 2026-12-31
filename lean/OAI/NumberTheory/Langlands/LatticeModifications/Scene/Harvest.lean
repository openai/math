module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Crop
public import OAI.NumberTheory.Langlands.LatticeModifications.DapClip

/-! # Sampling bounded vertices -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene

open _root_.CategoryTheory DG Lab Filter
open Catalog (family)

variable {σ I : Type} {L : Lab σ}

section
variable (A : Scene L) (m : Seal.Mode) (U : UFrame I) (B : I → Scene L)
    (n : Seal.Mode)
    (F : (A.sec m).C ⟶ (family U (fun i => (B i).sec n)).book.C)

/-- A dense sampling with each vertex eventually in one of a system
of windows (`w` selects row seeds for each bound `r`). -/
def Harvest {R : Type} (w : R → ∀ i, (B i).seed.Obj → Prop) : Prop :=
  ∃ (G : Graph) (f : G.Map A.seed) (s : ∀ i, G.Dap (B i).seed),
    A.Dense m f ∧ Graph.Dap.Total U.f s ∧
    (family U (fun i => (B i).sec n)).bup.Issues
      (fun i => (s i).fill ((B i).gen n)) (((A.gen m).pre f).post F.h) ∧
    ∀ x, ∃ r, ∀ᶠ i in U.f, ∀ ok, w r i ((s i).obj x ok)
end

end OAI.NumberTheory.Langlands.LatticeModifications.Scene
