module

public import OAI.NumberTheory.Langlands.Wires.ThroughDefs

/-!
# Scalars in through matrices

In this file matrices inherit the central depth-operation (when modules have it).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Wires

open scoped Ac

universe u
variable {N C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] (W : Wires N C)

/-- Scalar through matrix (central depth shift). -/
def scalar (s : ℝ) (X : N) : W.Mat X X :=
  W.mkMat (fun _ => tau s _) (fun _ _ _ => tau_nat s _)

@[simp]
theorem coeff_scalar (s : ℝ) (X : N) (d : ℝ) :
    W.coeff (W.scalar s X) d = tau s (W.eval d X) := rfl

theorem scalar_nonpos {s : ℝ} (hs : s ≤ 0) (X : N) :
    W.scalar s X = aid (W.wire X) :=
  W.coeff_ext fun _ => tau_nonpos hs _

@[simp]
theorem scalar_zero (X : N) :
    W.scalar 0 X = aid (W.wire X) := W.scalar_nonpos le_rfl X

theorem scalar_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (X : N) :
    W.scalar (s + t) X = W.scalar s X ≫ₐ W.scalar t X :=
  W.coeff_ext fun _ => tau_add hs ht _

theorem scalar_seq (s : ℝ) {X Y : N} (f : W.Mat X Y) :
    W.scalar s X ≫ₐ f = f ≫ₐ W.scalar s Y :=
  W.coeff_ext fun _ => tau_nat s _

instance : Tau W.int where
  tau := W.scalar
  tau_nonpos hs := W.scalar_nonpos hs
  tau_add hs ht := W.scalar_add hs ht
  tau_nat s _ _ _ := W.scalar_seq s _

end OAI.NumberTheory.Langlands.Wires
