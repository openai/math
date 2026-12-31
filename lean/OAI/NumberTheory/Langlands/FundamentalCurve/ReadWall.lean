module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gap
public import OAI.NumberTheory.Langlands.Sb.Wall
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.TensorSbBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Read through a pair splitting; loss from braid defect. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

private lemma submod {C : Ac} [Abel C] {X : C} {a} (r : IsReading a)
    {D U V : Sb X} (hu : D ≤ U) (hv : D ≤ V) (A : Sb X) :
    readGap a A D ≤ readGap a A U + readGap a A V +
      (a D.quot + a (U ⊔ V).quot - (a U.quot + a V.quot)) := by
  have h := r.gap_triangle U (A ⊔ D) V
  simp only [r.gap_eq] at *
  rw [sup_comm U (A ⊔ D), sup_assoc, sup_of_le_right hu, sup_assoc, sup_of_le_right hv] at h
  linarith only [h]

variable {R : Arith} {X Y : R.Bundle} {a : R.C → ℝ}

theorem isSat_wall {p q} (hp : X.Rational p) (hq : Y.Rational q) :
    (X.tensor Y).IsSat (p.wall q) ((X.sat p).wall (Y.sat q)) := by
  have := hp.isSat.2
  have := hq.isSat.2
  refine ⟨?_, .of_iso ((X.sat p).wallQuot (Y.sat q))⟩
  rw [Sb.wall, Sb.wall, ← Sb.tensor_top, ← Sb.top_tensor, Bundle.fiber_sup, Bundle.fiber_tensor,
    Bundle.fiber_tensor, hp.fiber_sat, hq.fiber_sat]
  simp [Sb.top_tensor, Sb.tensor_top]

theorem IsReading.gap_wall (r : IsReading a) (s : Spectator a)
    {X Y : R.C} (U V : Sb X) (D : Sb Y) [IsBundle D.quot] :
    readGap a (U.wall D) (V.wall D) = readGap a U V * R.rk D.quot := by
  rw [r.gap_eq, r.gap_eq, ← Sb.sup_wall, r.iso (V.wallQuot D), r.iso ((U ⊔ V).wallQuot D),
    s, s, sub_mul]

private lemma spectator_wall (r : IsReading a) (s : Spectator a)
    {X Y : R.C} (U : Sb X) [IsBundle U.quot] (V : Sb Y) :
    a (U.wall V).quot = R.rk U.quot * a V.quot := by
  rw [r.iso (U.wallQuot V), r.iso (tBraid ..), s, mul_comm]

theorem IsProbe.wall_split {c : ℝ} (r : IsProbe a c) (s : Spectator a)
    {X Y : R.C} {U V D : Sb Y} [IsBundle U.quot] [IsBundle V.quot] [IsBundle D.quot]
    (hu : D ≤ U) (hv : D ≤ V) (hr : R.rk D.quot = R.rk U.quot + R.rk V.quot)
    (E : Sb X) [IsBundle E.quot] (A : Sb (X ⊗ₒ Y)) :
    readGap a A (E.wall D) ≤ readGap a A (E.wall U) + readGap a A (E.wall V) +
      R.rk E.quot * a (U ⊔ V).quot := by
  refine (submod r.read (Sb.wall_mono le_rfl hu) (Sb.wall_mono le_rfl hv) A).trans_eq ?_
  rw [← Sb.wall_sup]
  simp only [spectator_wall r.read s E]
  rw [r.bundle D.quot, r.bundle U.quot, r.bundle V.quot, hr]
  ring

end OAI.NumberTheory.Langlands.FundamentalCurve
