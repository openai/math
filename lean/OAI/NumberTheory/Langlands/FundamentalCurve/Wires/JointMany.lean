module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.Single
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Wire
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.ManyUnits
import OAI.NumberTheory.Langlands.FundamentalCurve.WireBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Local
import Mathlib.RingTheory.TensorProduct.Basic

/-! # A joint algebra on a product wire -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires
open CategoryTheory Algebra.TensorProduct
open scoped Ac TensorProduct

variable {G : Ground} {A : Arena G} {k : Type} [Field k] (W : Wires A k) [W.Laws]

/-- Two rational actions can be read together on the tensor product,
over a coefficient algebra with many units. -/
public theorem joint_many {B C : CommAlgCat.{0} k} {X Y : W.C}
    [(W.meter (X ⊗ₒ Y)).Regular]
    {ρ : B →ₐ[k] W.End X} {σ : C →ₐ[k] W.End Y}
    (hr : (W.meter X).Rational ρ) (hs : (W.meter Y).Rational σ) :
    ∃ (S : CommAlgCat.{0} k) (f : B ⟶ S) (g : C ⟶ S) (τ : S →ₐ[k] W.End (X ⊗ₒ Y)),
      Trop.ManyUnits k S ∧ (W.meter _).Rational τ ∧
      (∀ x, τ (f x) = KEnd.left _ X Y (ρ x)) ∧
      (∀ y, τ (g y) = KEnd.right _ X Y (σ y)) := by
  let r := (KEnd.left W.scalar X Y).comp ρ
  let s := (KEnd.right W.scalar X Y).comp σ
  have hc : ∀ x y, Commute (r x) (s y) := fun _ _ => KEnd.commute ..
  let t := lift r s hc
  have ht (z) : (W.meter _).rat (t z) := by
    rw [meter_rat]
    induction z with
    | add _ _ h h' => rw [map_add,map_add]; exact W.score.rat_add h h'
    | tmul x y =>
      rw [lift_tmul]
      dsimp only [r,s, AlgHom.coe_comp, Function.comp_apply]
      rw [KEnd.hom_left_mul_right]
      exact (W.tensorFacts (hr x) (hs y)).rat
  have hh := Reading.ok_fixed ht
  let R := Reading.fixed t
  refine ⟨CommAlgCat.of k R.Local,
    CommAlgCat.ofHom (R.inc.comp includeLeft), CommAlgCat.ofHom (R.inc.comp includeRight),
    R.localize.eval 0, hh.manyUnits, hh.localize.rat 0, fun x => ?_, fun y => ?_⟩
  · exact (R.localize_inc 0 _).trans (DFunLike.congr_fun (lift_comp_includeLeft r s hc) x)
  · exact (R.localize_inc 0 _).trans (DFunLike.congr_fun (lift_comp_includeRight r s hc) y)

end OAI.NumberTheory.Langlands.FundamentalCurve.Wires
