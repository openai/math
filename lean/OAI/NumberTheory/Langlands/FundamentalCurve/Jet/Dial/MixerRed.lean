module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Mixer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowCylinder
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic

/-!
# Reduction through a mixer
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac

variable {ι : Type} [Fintype ι] {R : Arith} {D X Y : ι → R.Bundle} {S T E : R.Bundle}
variable {v : R.Place} (j : Specialization v) [j.Good] (a b : ℝ)

lemma Table.sp (s : Table X S) (L : ∀ i, (X i).Cut) :
    j.sp a b S (s.gen.bundle L) =
    (s.rows.map (v.reduce a b)).bundle (fun i => j.sp a b (X i) (L i)) := by
  apply le_antisymm
  · rw [Rows.le_bundle]
    intro i
    exact j.push_sp_le a b S (X i) (s.rows.proj i) (s.gen.proj_bundle L i).le
  rw [Rows.bundle_le]
  intro i
  exact j.push_sp_le a b (X i) S (s.rows.incl i) (s.gen.incl_le L i)

namespace Mixer

variable (s : Mixer D X S) (t : Mixer D Y T)

def red (v : R.Place) (a b : ℝ) :
    Mix (fun i => (D i).obj) (fun i => v.reduce a b (X i).obj) (v.reduce a b S.obj) :=
  s.obj.right (v.window a b)

lemma red_has {f : ∀ i, Mor (X i).obj (Y i).obj} {g : Mor S.obj T.obj}
    (h : s.obj.Has t.obj f g) (v : R.Place) (a b : ℝ) :
    (s.red v a b).Has (t.red v a b) (fun i => (v.reduce a b).map (f i))
      ((v.reduce a b).map g) :=
  h.right (aid _)

lemma sp (L : ∀ i, (X i).Cut) :
    j.sp a b S (s.gen.join L) =
      (s.red v a b).join (fun i => j.sp a b (X i) (L i)) := by
  refine (s.table.sp j a b _).trans ?_
  simp_rw [← Sb.top_tensor, Specialization.sp_top_tensor]
  simp only [red, Mix.right, Mix.join, Rows.bundle_reindex]
  rfl

lemma spTensor (C : R.Bundle) (L : ∀ i, (C.tensor (X i)).Cut) :
    j.spTensor a b C S ((s.amp C).gen.join L) =
      ((s.red v a b).left C.obj).join
        (fun i => j.spTensor a b C (X i) (L i)) := by
  unfold Specialization.spTensor
  rw [(s.amp C).sp j]
  exact (s.obj.assoc _ _).push _

lemma tensor_degree (D : R.Bundle) {W : R.C} [IsTorsion W] (U : Sb W) :
    R.deg ((tLeft D.obj).sub U).obj = D.rank * R.deg U.obj := by
  unfold AF.sub
  rw [R.deg_range_of_monic ((R.exact_left _).map_monic U.incl_monic)]
  change R.deg (D.obj ⊗ₒ U.obj) = _
  rw [R.deg_tensor, IsTorsion.rk_eq U.obj, mul_zero, add_zero, D.rank_eq_rk]

lemma red_degree (v : R.Place) (a b : ℝ) (L) :
    R.deg ((s.red v a b).join L).obj =
      ∑ i, (D i).rank * R.deg (L i).obj := by
  rw [Mix.join, Rows.degree]
  exact Finset.sum_congr rfl fun i _ => tensor_degree (D i) (L i)

end Mixer

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
