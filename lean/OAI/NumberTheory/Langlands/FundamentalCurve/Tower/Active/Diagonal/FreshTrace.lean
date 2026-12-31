module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Lines.AddrLat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Diagonal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage

/-!
# Freshness by trace exhaustion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith _root_.MeasureTheory Filter TimeGroup
open scoped Ac

namespace Active.Diagonal

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    [SecondCountableTopology T.K]
    {J : Type} [Finite J] {y i : J}
    [HaveAddress]
    {e : T.Active y} (d : e.Diagonal) [d.Good] (hi : i ≠ y)


theorem fresh_trace {X : e.R.C} (ht : e.R.rk X = 0) (s : ℝ) (f : T.Z → ℝ)
    (hf : Continuous f) (hc : HasCompactSupport f) (hx : ∫ z, f z ∂kappa T.K = e.R.deg X)
    (hr : ∀ U hU (ζ : (d.box i hi U hU).Eval),
      ζ.trace X s = f ((d.lines i hi).addr ζ)) :
    e.m.IsFresh X := by
  obtain ⟨U,hs,hU⟩ := Lines.big_cell _ hc
  let v := d.box i hi U hU
  have g := (d.lines i hi).address U hU
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (U : Set T.Z)) (by
    intro z hz
    by_contra h
    exact hz (hs (subset_tsupport _ h))),
    ← g.map, integral_map g.continuous.aemeasurable hf.aestronglyMeasurable,
    integral_smul_measure, ENNReal.toReal_ofReal hU.le,smul_eq_mul] at hx
  simp_rw [← hr] at hx
  let Y := v.reduce (-s) 0 X
  change U.size * (∫ ζ : v.Eval, ζ.len Y ∂v.law) = _ at hx
  have he : v.weight = U.size := (d.lines i hi).weight_box U hU
  rw [v.integral_len (v.isLocal_reduce ..),Place.len, ← he,
    mul_div_cancel₀ _ v.weight_pos.ne'] at hx
  let p : Mor X Y := (v.shiftUnit X).inv ≫ₐ v.proj (-s) 0 X
  have hp : p.Epic := (IsoA.inv_epic _).seq (v.proj_epic _ _ _)
  have k := e.R.deg_exact ⟨p.ker.incl_monic,p.exact_ker,hp⟩
  have : IsTorsion X := e.R.rk_eq_zero.mp ht
  have monic : p.Monic := Mor.monic_iff_ker.mpr (e.R.eq_bot_of_deg_eq_zero (by
    change e.R.deg Y = _ at hx
    linarith))
  have fw : e.m.IsFresh (v.window (-s) 0) :=
    Good.fresh i hi (U.layer 1) (by rwa [U.mass_layer zero_le_one,mul_one]) _ _
  exact ((fw.tensor X).of_monic (tBraid X _).hom_monic).of_monic monic

end Active.Diagonal
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
