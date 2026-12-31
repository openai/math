module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Escape
public import OAI.Optimization.Langlands.Thermal.Packing

/-!
# Chime collision target
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}
variable {ι : Type} {rel : ι → ι → Prop}
variable [NeutralTensor R] {p : Bank R rel} {S : Cell rel A}
variable {N P : ℕ}

/-- Cell with auxiliary probe independent of the spectator. -/
structure Chime (R : Arith) [Coherent R] [NeutralTensor R]
    (rel : ι → ι → Prop) (N : ℕ) where
  a : Reg R
  cell : Cell rel a
  z : Reg R
  probe : BS z
  go : Fin N → Link.On a z

namespace Chime

open Optimization.Langlands

variable (x : Chime R rel N)

def root : Shot x.a x.z := ⟨x.probe, .refl _⟩
def replay (j : Fin N) : Shot x.a x.z := ⟨x.probe, x.go j⟩
def tip (j : Fin N) : Shot x.a x.z := ending (x.go j)
def time := x.probe.sq
def slack (P : ℕ) := 1 / (100 * Thermal.horizon P)

structure Good (P : ℕ) (rep : ι → Fin N → Fin N) : Prop where
  legal : x.cell.Legal
  root : x.root.Ok
  mean : x.probe.mean = 0
  bound i : (x.cell.x i).sq ≤ ((P:ℝ)/4)^2 * x.time
  swap j k : (x.go j).Swap (x.go k)
  quiet i j :
    (x.root.view (x.cell.x i)).d ((x.replay j).view (x.cell.x i)) ^ 2 ≤
      (slack P ^ 2)^2 * x.time
  cover i j :
    ((x.tip (rep i j)).view (x.cell.x i)).d ((x.tip j).view (x.cell.x i)) ^ 2 ≤
      (slack P ^ 2)^2 * x.time

structure Size (P : ℕ) (rep : ι → Fin N → Fin N) : Prop where
  large : 100 ≤ P
  count : N = 2^(P^40)
  labels i : (Nat.card (Set.range (rep i)) : ℝ) ≤ Real.exp ((P:ℝ)/4)

end Chime

/-- Collision under a sector-wise clustering hypothesis. -/
def ChimeCollision (R : Arith) [Coherent R] [NeutralTensor R] : Prop :=
  ∀ {ι : Type} [Fintype ι] [Nonempty ι] {rel : ι → ι → Prop} {P N : ℕ}
    {rep : ι → Fin N → Fin N} (p : Bank R rel) (x : Chime R rel N),
    Chime.Size P rep → x.Good P rep → x.time = 1 →
      ∃ (E : Reg R) (F : BS (E ⊗ᵣ x.a)) (j k : Fin N),
        Admit p x.cell F ∧ j ≠ k ∧
          ((x.tip j).see F).d ((x.tip k).see F) ^ 2 ≤ 1 / (P:ℝ)^8

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
