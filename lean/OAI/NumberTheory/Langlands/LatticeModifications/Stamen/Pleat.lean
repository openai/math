module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Interval
public import OAI.NumberTheory.Langlands.Cloud.CloudShade
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFBasic

/-!
# The period slit in the cloud

Its price follows by rank-nullity on the scalar and on reduction
to the smaller width: both have the same kernel on a wire.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen
open PIT
open scoped Ac

variable (A : Cloud) [QLinear A.C] [Wires.ExtensionKit.{0,0}] [A.Central]
    {d W : {r : ℝ // 0 < r}}

lemma reads_cloud (h : d ≤ W) (X : A.armor.B.N) :
    Reads (A.scalar W ((W : ℝ) - d)) ((d : ℝ)/W) ((A.armor.eye W).eval X) := by
  have k := A.reduce_epic h X
  have e := (len _).ker_add_rk (A.reduce h X)
  have e' := (len _).ker_add_rk
    ((A.scalar W ((W : ℝ) - d)).app ((A.armor.eye W).eval X))
  rw [A.ker_scalar h X, ← A.ker_reduce h X] at e'
  have i := add_left_cancel (e'.trans e.symm)
  rw [(len _).rk_epic k] at i
  change (len _).rk _ = _
  rw [i, ← inv_div (W : ℝ)]
  symm
  apply (inv_mul_eq_iff_eq_mul₀ (div_pos W.prop d.prop).ne').2
  rw [A.broaden_len, (A.armor.eye d).len_eval, (A.armor.eye W).len_eval,
    A.armor.scale d, A.armor.scale W]

lemma cloud_compatible (t : ℝ) :
    (A.armor.lamp W).Compatible (A.scalar W t) :=
  fun X Y => (A.scalar_wr_eval W t X Y).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
