module

import OAI.NumberTheory.Langlands.EN.EShift
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Spectrum
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.LayerTwist
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.WitnessTwist
public import OAI.NumberTheory.Langlands.FundamentalCurve.CriterionAPI

/-!
# Recovering optimizer retention from a self-pair
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

private theorem transfer {R : Arith} {X : R.G} {L M : Form X}
    {s : Set (Sb X)} (k : L.rep.KeepsOpt s)
    (w : ℝ) (h : ∀ p, L.d p = M.d p + ↑(w * rk p)) :
    M.rep.KeepsOpt s := by
  refine ⟨k.closed,k.bot,k.top,k.sup,k.inf,?_⟩
  intro J hJ x
  have eq : M.rep.payoff J x = L.rep.payoff J (w+x) := by
    ext p
    rw [Bundle.payoff,Bundle.payoff,← Form.d,← Form.d,h]
    rw [add_right_comm (M.d p) (↑(w * rk p)), add_mul,
      EN.add_coe_sub _ (w * rk p),
      show w * rk p - (w * rk p + x * rk p) = -(x * rk p) by ring, EReal.coe_neg]
    rfl
  obtain ⟨p,b,c⟩ := k.optimum J hJ (w+x)
  refine ⟨p,b,?_⟩
  change _ = iSup (M.rep.payoff J x)
  rw [eq]
  exact c

open Filter

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J] {y : J}
    (A : T.Atlas) [A.Valid] {e : T.Active y}
    [A.Unit] [e.Valid] [LookAPI] [ActiveTapeAPI]
    [B.Valid] [T.Valid] [SecondCountableTopology T.K]
    [CriterionAPI] (d : e.Diagonal) [d.Good]

include A
theorem spectral_of {ι : Type} (l : ι → Pattern T y)
    {X : B.R.N} (E : LineExpr ι X) : Spectral d l E := by
  obtain ⟨q,h⟩ := (layer_twist A .id d d.hinged_one l E).exists
  have g := d_witness d q (express d l E)
  refine transfer (L := witnessLine d q +ᵥ express d l E)
     (CriterionAPI.keeps (A := A) h.left ?_) _ g
  intro ε he
  refine Eventually.frequently ?_
  filter_upwards [eventually_gt_atTop 0] with w hw
  obtain ⟨p,hp,_⟩ := h.twin hw
  refine ⟨hw.le,_,(looks A e 1 hw).live,le_rfl,p,hp.look,?_⟩
  rw [A.mult,one_mul]
  refine le_trans ?_ (le_add_of_nonneg_right he.le)
  simpa only [express, scale_one, one_mul, mul_one] using hp.pays
end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
