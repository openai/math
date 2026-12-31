module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Amber
public import OAI.NumberTheory.Langlands.LatticeModifications.Metal
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence
import OAI.NumberTheory.Langlands.LatticeModifications.Bench.PowerRetract
import OAI.NumberTheory.Langlands.Price.IsIntegral.IntegralHeart

/-!
# Normalization formula for readings at a stamp

The stamp auxiliary can be removed: the charge is the ultralimit of
the full wire length in stamp units. In applications on Live pairs,
use the identification supplied by `Watch.iso`.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter _root_.CategoryTheory
open scoped Ac Topology

variable {I : Type} {M : Machine I}

/-- Stamp word with unit auxiliary. -/
def Stamp.unitBatch (b : Stamp M) : Batch M.N :=
  .word b.text (fun i => tUnit (M.N i))

namespace Viewer

variable (v : Viewer M)

/-- Full length at the viewer. -/
def valueLength (a : Batch M.N) (i : I) : ℝ := len _ (v.obj a i)

lemma valueLength_eq (a : Batch M.N) (i) :
    v.valueLength a i =
      (v.lamp i).eye.scale *
      ∑ j, (M.bench i).rank (M.base i ((a i).term j)) := by
  refine ((v.lamp i).eye.len_eval (M.wire i (a i))).trans ?_
  rw [Machine.wire, Bench.Box.rank_bipro]

lemma valueLength_stamp (b : Stamp M) (x y : Batch M.N) (i) :
    v.valueLength ((b.batch.mul x).mul y) i =
      (M.bench i).rank (b.aux i) * v.valueLength ((b.unitBatch.mul x).mul y) i := by
  rw [valueLength_eq, valueLength_eq, mul_left_comm _ (v.lamp i).eye.scale]
  apply congrArg ((v.lamp i).eye.scale * ·)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  let X := ((x i).term j.1.2).aux
  let Y := ((y i).term j.2).aux
  let Z := (M.R i).v ((((b.batch.mul x).mul y i).term j).g)
  let r := (M.bench i).rank
  change r (((b.aux i ⊗ₒ X) ⊗ₒ Y) ⊗ₒ Z) =
    r (b.aux i) * r (((tUnit _ ⊗ₒ X) ⊗ₒ Y) ⊗ₒ Z)
  simp [r, mul_assoc]

private lemma scale {l : Filter I} {u r x : I → ℝ} {c : ℝ}
    (h : Tendsto (fun i => u i * r i) l (𝓝 1))
    (k : Tendsto (fun i => r i * x i) l (𝓝 c)) :
    Tendsto (fun i => x i / u i) l (𝓝 c) := by
  have t := k.div h one_ne_zero
  rw [div_one] at t
  apply t.congr'
  filter_upwards [h.eventually_ne one_ne_zero] with i hi
  rw [Pi.div_apply, mul_comm (u i), mul_div_mul_left _ _ (right_ne_zero_of_mul hi)]

variable [Serre.Available.{0}]

/-- The charge of a reading identified with the step wire value is
the limit of viewed lengths without the stamp auxiliary, in stamp units. -/
theorem stamp_charge {s : Station I} {b : Stamp M} (h : b.Normal s)
    {A : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Mint (glass s.U (fun i => (v.lamp i).H))} (g : A.Good 1)
    (x y : Batch M.N) (ok : (s.U.ranked _).ok (v.obj ((b.batch.mul x).mul y)))
    {Z : A.metal.C.Obj}
    (e : Z ≅ A.up.obj ((s.U.ranked _).totalObj (v.obj ((b.batch.mul x).mul y)))) :
    Tendsto (fun i => Complex.ofReal
      (v.valueLength ((b.unitBatch.mul x).mul y) i / s.unit b.mark i))
      s.U.f (𝓝 (A.metal.price.Z Z)) := by
  rw [A.metal.price.Z_iso e, ULPlan.totalObj_eq _ _ ok]
  let X := (s.U.ranked _).obj _ ok
  change Tendsto _ _ (𝓝 (A.metal.price.Z (A.lift X).1))
  rw [g.metal.integral.Z_iHeart, g.mass, one_mul]
  apply Complex.continuous_ofReal.continuousAt.tendsto.comp
  apply scale h.factor
  simp_rw [← valueLength_stamp]
  exact s.U.ranked_transfers _ X

end Viewer

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
