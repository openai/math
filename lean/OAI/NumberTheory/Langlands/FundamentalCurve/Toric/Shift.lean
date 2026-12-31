module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Escape
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Wheel

/-!
# Shift and transfer target
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}
variable [NeutralTensor R] {ι : Type}

structure Shift (ι : Type) (A W : Reg R) where
  x : W.Cut
  sh : ι → Link.On A W

namespace Shift
open Link BS
variable {Z W Q : Reg R} (d : Shift ι A W)

def shot (i : ι) : Shot A W := ⟨ind d.x, d.sh i⟩

/-- Static under shifts. -/
def Static (F : BS (B ⊗ᵣ A)) :=
  ∀ i, (ending (d.sh i)).see F = (ending (refl _)).see F

/-- Sector cost of a shot. -/
def fee [Fintype ι] [Nonempty ι] (w : Wheel ι Z) (v : R.Place) (T : ℝ) (F : BS (B ⊗ᵣ A)) :=
  w.cost v T (fun i => (d.shot i).see F)

/-- Substituted shift using a probe. -/
def pull (g : On A Q) : Shift ι (A ⊗ᵣ Q) W where
  x := d.x
  sh i :=
    (g.symm.after W) ≫ᵢ swR .. ≫ᵢ (d.sh i).after Q ≫ᵢ swR .. ≫ᵢ g.after W

/-- Witness: the substituted shots can themselves be brought near
a target with the word register omitted, using free noise there. -/
def Witness (g : On A Q) (target : ι → (Q ⊗ᵣ W).Cut) (ε : ℝ) :=
  ∃ L : BS A, L.Free ∧ L.mean = 0 ∧
    (∀ i, ((L ⊗ₛ 0) ⊗ₛ 0).mv ((d.pull g).sh i) = (L ⊗ₛ 0) ⊗ₛ 0) ∧
    (∀ i, ((((d.pull g).shot i).view (L ⊗ₛ 0)).mv (assoc ..)).d₁
      (L ⊗ₛ ind (target i)) ≤ ε)

end Shift
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
