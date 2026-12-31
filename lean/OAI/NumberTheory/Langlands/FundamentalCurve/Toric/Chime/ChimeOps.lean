module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Chime
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Shot.ShotZip
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.EscapeTensor
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Link.Swap
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSIndep
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Cell

/-!
# Chime algebra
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
variable {rep : ι → Fin N → Fin N}

namespace Chime
open Link BS
variable (x y : Chime R rel N)

@[implicit_reducible] def scale (r : ℝ) : Chime R rel N :=
  ⟨x.a, x.cell.scale r, x.z, x.probe.scale r, x.go⟩

@[implicit_reducible] def zip : Chime R rel N :=
  ⟨x.a ⊗ᵣ y.a, x.cell.tensor y.cell, x.z ⊗ᵣ y.z, x.probe ⊗ₛ y.probe,
    fun j => (x.go j).zip (y.go j)⟩

lemma time_nonneg : 0 ≤ x.time := x.probe.sq_nn

section
variable (r : ℝ)
lemma scale_x (i : ι) :
    (x.scale r).cell.x i = (x.cell.x i).scale r := rfl
lemma scale_root : (x.scale r).root = x.root.scale r := rfl
lemma scale_replay (j : Fin N) :
    (x.scale r).replay j = (x.replay j).scale r := rfl
lemma scale_tip (j : Fin N) :
    (x.scale r).tip j = (x.tip j).scale r := by
  simp only [tip, ending, Shot.scale, zero_scale]; rfl

variable {r} (h : 0 ≤ r)
include h

lemma time_scale : (x.scale r).time = r^2 * x.time := x.probe.sq_scale h

variable {x}

lemma Good.scale (g : x.Good P rep) : (x.scale r).Good P rep where
  legal := g.legal.scale h
  root := ⟨g.root.free.scale _, g.root.simple.scale _⟩
  mean := by
    change (x.probe.scale r).mean = _
    rw [mean_scale _ h, g.mean, mul_zero]
  swap := g.swap
  bound i := by
    rw [scale_x, sq_scale _ h, time_scale _ h, mul_left_comm _ (r^2)]
    exact mul_le_mul_of_nonneg_left (g.bound _) (sq_nonneg _)
  quiet i j := by
    rw [scale_x, scale_root, scale_replay, ← Shot.scale_view, ← Shot.scale_view,
      d_scale _ _ h, mul_pow, time_scale _ h, mul_left_comm _ (r^2)]
    exact mul_le_mul_of_nonneg_left (g.quiet ..) (sq_nonneg _)
  cover i j := by
    rw [scale_x, scale_tip, scale_tip, ← Shot.scale_view, ← Shot.scale_view,
      d_scale _ _ h, mul_pow, time_scale _ h, mul_left_comm _ (r^2)]
    exact mul_le_mul_of_nonneg_left (g.cover ..) (sq_nonneg _)

end

lemma zip_x (i : ι) : (x.zip y).cell.x i = x.cell.x i ⊗ₛ y.cell.x i := rfl

lemma zip_replay (j : Fin N) :
    (x.zip y).replay j = (x.replay j).zip (y.replay j) := rfl

lemma zip_tip (j : Fin N) : (x.zip y).tip j = (x.tip j).zip (y.tip j) := by
  simp only [tip, ending, Shot.zip, tensor_zero_zero]; rfl

lemma zip_root : (x.zip y).root = x.root.zip y.root := by
  simp only [root, Shot.zip, Link.zip]
  congr 1
  cable

variable {x}

lemma Good.time_zip (g : x.Good P rep) : (x.zip y).time = x.time + y.time := by
  change (x.probe ⊗ₛ y.probe).sq = x.probe.sq + y.probe.sq
  rw [sq_tensor, g.mean, zero_mul, mul_zero, add_zero]

variable {y}

lemma Good.zip (g : x.Good P rep) (h : y.Good P rep) : (x.zip y).Good P rep where
  legal := g.legal.tensor h.legal
  root := ⟨g.root.free.tensor h.root.free, g.root.simple.tensor h.root.simple⟩
  mean := by
    change (x.probe ⊗ₛ y.probe).mean = _
    rw [mean_tensor, g.mean, h.mean, add_zero]
  swap j k := (g.swap ..).zip (h.swap ..)
  bound i := by
    rw [zip_x, sq_tensor, g.legal.box.center, zero_mul, mul_zero, add_zero,
      g.time_zip, mul_add]
    exact add_le_add (g.bound _) (h.bound _)
  quiet i j := by
    rw [zip_x, zip_root, zip_replay, g.time_zip, mul_add, Shot.d_sq_view_zip]
    · exact add_le_add (g.quiet ..) (h.quiet ..)
    · rfl
  cover i j := by
    rw [zip_x, zip_tip, zip_tip, g.time_zip, mul_add, Shot.d_sq_view_zip]
    · exact add_le_add (g.cover ..) (h.cover ..)
    · rfl

/-- Nonempty weighted words in `x`, allowing binary association and nonnegative
scaling at any node. -/
inductive Word (x : Chime R rel N) : Chime R rel N → Prop
  | letter : Word x x
  | scale {z : Chime R rel N} {r : ℝ} : Word x z → 0 ≤ r → Word x (z.scale r)
  | zip {z w : Chime R rel N} : Word x z → Word x w → Word x (z.zip w)

lemma Word.escape [Fintype ι] (api : AdmitEstimates p)
    (h : Word x y) (g : x.Good P rep) {j k : Fin N}
    (e : Escape p x.cell (x.go j) (x.go k) (x.time / (P:ℝ)^8)) :
    y.Good P rep ∧ Escape p y.cell (y.go j) (y.go k) (y.time / (P:ℝ)^8) := by
  induction h with
  | letter => exact ⟨g,e⟩
  | scale _ hr ih =>
    rw [time_scale _ hr, mul_div_assoc]
    exact ⟨ih.1.scale hr, ih.2.scale hr⟩
  | zip _ _ l r =>
    rw [l.1.time_zip, add_div]
    exact ⟨l.1.zip r.1, Escape.zip api l.1.legal r.1.legal l.2 r.2 (r.1.swap ..)⟩

end Chime
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
