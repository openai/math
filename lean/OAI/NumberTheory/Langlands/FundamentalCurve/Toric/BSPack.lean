module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSCallFn
public import OAI.Optimization.Langlands.Thermal.Packing

/-!
# Packing for BS probes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}
variable [NeutralTensor R]

@[implicit_reducible]
def Reg.tower (A : Reg R) : ℕ → Reg R
  | 0 => 1
  | n+1 => A.tower n ⊗ᵣ A

namespace BS

open Optimization.Langlands

def word (F : BS A) : (w : List ℝ) → BS (A.tower w.length)
  | [] => 0
  | t :: w => word F w ⊗ₛ F.scale t

variable {N : ℕ} [NeZero N]

structure Test (P : ℕ) (F : BS A) (G : Fin N → BS A) : Prop where
  center : F.mean = 0
  centers : ∀ j, (G j).mean = 0
  small : F.d 0 ≤ P
  smalls : ∀ j, (G j).d 0 ≤ P
  lower : ∀ j, 1 - Thermal.tol P ≤ F.d (G j)^2
  upper : ∀ j, F.d (G j)^2 ≤ 4
  heat : ∃ η > (0:ℝ), ∀ w : List ℝ, (∀ t ∈ w, t ∈ Set.Icc 0 η) →
    Thermal.clock w ≤ Thermal.horizon P →
      (F.word w).heat (roof (fun j => (G j).word w)) 1 ≤
        Real.exp (Thermal.clock w / 2 + P)

variable (R)
def Packing : Prop :=
  ∀ (P N : ℕ) [NeZero N], 10 ≤ P → N = 2^(P^40) →
  ∀ {A : Reg R} {F : BS A} {G : Fin N → BS A}, Test P F G →
    ∃ i j, i ≠ j ∧ (G i).d (G j)^2 ≤ 1 / (P : ℝ)^8

end BS

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
