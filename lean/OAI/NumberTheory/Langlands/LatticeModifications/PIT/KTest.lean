module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Squeeze

/-!
# Ordinary Koszul layer tests

Estimates for axes specified by step operations on a common battery.
Like other ordinary criteria, it suffices to test on plain marks at
a given white input width.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Cube
open scoped Ac

variable {I : Type} {M : Machine I} {p : Lamps M} {n : ℕ}

def fill (Y : Fin n → I → Tokens) (s : Vtx n) (i : I) : Tokens :=
  (Finset.univ.filter (fun j => s j = true)).biUnion fun j => Y j i

variable {Y : Fin n → I → Tokens} {E : Battery M}

variable (f : ∀ j, StepOp (Y j) E)

variable (p) in
/-- Action on vertex words `D`. -/
def spoke (i : I) (D : Vtx n → Tokens) (s t : Vtx n) (e : Edge s t) :=
  (f e.step.choose).spin p i (D s) (D t)

/-- Koszul defect at given vertex words. -/
def tooth (P Q : Vtx n → Plate p) (i : I) (D : Vtx n → Tokens) (k : ℕ) : (p i).C :=
  gap _ (spoke p f i D)
    (fun s => (P s).wr i (D s) (E i))
    (fun s => (Q s).wr i (D s) (E i)) k

/-- Koszul estimate (all layers), increments assembled freely over a mark. -/
def OrdKS (s : Station I) (x : Qty) (P Q : Vtx n → Plate p)
    (f : ∀ j, StepOp (Y j) E) : Prop :=
  ∀ A m, OrdMark s x A m → Fits s A m (full Y) →
    ∀ k, Small s p m (fun i => tooth f P Q i (fun v => A i ∪ fill Y v i) k)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
