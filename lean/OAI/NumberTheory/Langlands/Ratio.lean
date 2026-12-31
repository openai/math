module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PointCore
public import OAI.NumberTheory.Langlands.FundamentalCurve.Probe
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsCat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SizeBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsAction

/-!
# Torsion ratios

Tensoring a torsion object defines a probe via any torsion size. We also deduce
from `HavePointCore` the useful tensor length bound theorem: if all points assign
at most `M` to `X`, then tensoring by `X` scales any torsion size by at most `M`.
In particular an object invisible at all points annihilates all torsion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

theorem IsReading.div {C : Ac.{0}} [Abel C] {a : C → ℝ} (ha : IsReading a)
    {c : ℝ} (hc : 0 ≤ c) : IsReading (fun X => a X / c) := by
  obtain ⟨D,_,F,l,h,rfl⟩ := ha
  exact ⟨D, inferInstance, F, {
    toFun := fun X => l X / c
    nonneg := fun X => div_nonneg (l.nonneg X) hc
    zero := by rw [l.zero, zero_div]
    add := fun s => by rw [l.add s, add_div]
  }, h, rfl⟩

theorem IsProbe.div {R : Arith} {a : R.C → ℝ} {c : ℝ} (ha : IsProbe a c)
    (hc : 0 < c) : IsProbe (fun X => a X / c) 1 where
  read := ha.read.div hc.le
  bundle X _ := by rw [ha.bundle, mul_div_cancel_left₀ _ hc.ne', one_mul]

end OAI.NumberTheory.Langlands.FundamentalCurve

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsTorsionSize

open FundamentalCurve
open scoped Ac

variable {R : Arith} {l : R.C → ℝ}

/-- The additive length on the torsion category. -/
def torsLength (hl : IsTorsionSize l) : Length R.Tors ℝ where
  toFun X := l (R.forgetTors X)
  zero := hl.zero
  nonneg _ := hl.nonneg _
  add s := hl.add (R.torsSub.incl_exact s)

variable (hl : IsTorsionSize l) (N : R.C) [hn : IsTorsion N]
include hl

theorem probe : IsProbe (fun X => l (N ⊗ₒ X)) (l N) where
  read := isReading hl.torsLength (R.good_torsAction.rightExact_left ⟨N, hn⟩)
  bundle X _ := by rw [hl.tensor_right, mul_comm]

theorem spectator : Spectator (fun X => l (N ⊗ₒ X)) := by
  intro X B _
  dsimp only
  rw [hl.iso (tAssoc N X B).symm, hl.tensor_right, mul_comm]

theorem ratio (h : 0 < l N) : IsProbe (Point.ratio l N) 1 :=
  (hl.probe N).div h

variable [HavePointCore]

/-- Tensoring scales a torsion size by at most the largest point value. -/
theorem tensor_le_of_point (X : R.C) {M : ℝ}
    (h : ∀ x : Point R, x.coord ∈ Point.ratioSet l → x X ≤ M) :
    l (N ⊗ₒ X) ≤ M * l N := by
  rcases (hl.nonneg N).eq_or_lt with hz | hp
  · rw [← hz, mul_zero]
    exact ((hl.probe N).vanish hz.symm X).le
  obtain ⟨x,hx,hb⟩ := Point.exists_ratio_le hl N hp X
  exact (div_le_iff₀ hp).mp (hb.trans (h x hx))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsTorsionSize

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

variable [HavePointCore] {R : Arith}

/-- Invisibility implies annihilation. -/
theorem tensor_isZero_of_point (N X : R.C) [IsTorsion N] (h : ∀ x : Point R, x X = 0) :
    IsZeroA (N ⊗ₒ X) := by
  have hl := (IsBoundedSize.degree R).toIsTorsionSize
  have e := hl.tensor_le_of_point N X fun x _ => (h x).le
  rw [zero_mul] at e
  exact R.deg_eq_zero.mp (le_antisymm e (R.deg_nonneg _))

end OAI.NumberTheory.Langlands.FundamentalCurve
