module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal.Scenario.Structural
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal.Prices
import OAI.NumberTheory.Langlands.AcBasic

/-! # Scenario exp-price sum and face -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal

open Bose Tensor Filter Topology Matrix Kronecker Classical
open scoped Ac

variable {K : Type} [Field K] {T : Thermal K} {A B D E : Row Wires}

namespace Scenario

variable (a : T.Scenario)

/-- Exponentiate the V-price. -/
def Eprice (x : T.Raw A) (f : Mor A.obj B.obj) (y : T.Raw B) (J : ℝ) : ENNReal :=
  EReal.exp (a.V x f y J / J)

def rebate (A : Row Wires) (J : ℝ) (i : Index) : ENNReal :=
  EReal.exp (↑(-(J * bg A i)) / ↑(a.band J i / i.s))

lemma rebate_eq (h : A.Same B) (J : ℝ) (i : Index) :
    a.rebate A J i = a.rebate B J i := by
  rw [rebate,rebate,bg_eq h]

lemma band_pos (hc : a.Clear) {J : ℝ} (hJ : 0 < J) :
    ∀ᶠ i in omega.f, 0 < a.band J i := by
  filter_upwards [(hc J hJ.le).eventually (lt_mem_nhds hJ)] with i hi
  exact (div_pos_iff_of_pos_right i.s_pos).mp hi


lemma tends_div {α : Type} {l : Filter α} {g : α → EReal} {f : α → ℝ}
    {c : ℝ} {d : EReal} (hg : Tendsto g l (𝓝 d)) (hf : Tendsto f l (𝓝 c)) (hc : 0 < c) :
    Tendsto (fun i => g i / (f i : EReal)) l (𝓝 (d / c)) := by
  simpa only [EReal.coe_inv, show ∀ x y : EReal, x / y = x * y⁻¹ from fun _ _ => rfl, mul_comm] using
    tends_mul (hf.inv₀ hc.ne') hg (inv_pos.mpr hc)

set_option backward.isDefEq.respectTransparency.types false in
lemma tends_spark (hc : a.Clear) {J : ℝ} (hJ : 0 < J)
    (x : T.Raw A) (f : Mor A.obj B.obj) (y : T.Raw B) :
    Tendsto (fun i => spark (a.p i) (a.band J i) (i.s * J)
      (a.dn x i) (f.wireOver K i.n) (a.up y i) * a.rebate A J i)
      omega.f (𝓝 (a.Eprice x f y J)) := by
  have v := tends_div (a.tends x f y J) (hc J hJ.le) hJ
  apply ((ENNReal.continuous_exp.tendsto _).comp v).congr'
  filter_upwards [a.band_pos hc hJ] with i hi
  have hp : 0 ≤ (↑(a.band J i / i.s) : EReal) := by
    exact_mod_cast (div_pos hi i.s_pos).le
  rw [Function.comp_apply, Scenario.v, trim, show ∀ x y : EReal, x - y = x + -y from fun _ _ => rfl,
    EReal.add_div_of_nonneg_right hp,EReal.div_div,← EReal.coe_mul,
    mul_div_cancel₀ _ i.s_pos.ne', EReal.exp_add,←EReal.coe_neg]
  rfl

lemma dn_sum (h : A.Same B) (x : T.Raw A) (y : T.Raw B) (i : Index) :
    a.dn (x.sum h y) i = forkSum i.sites (a.dn x i) (a.dn y i) := rfl
lemma up_sum (h : A.Same B) (x : T.Raw A) (y : T.Raw B) (i : Index) :
    a.up (x.sum h y) i = forkSum i.sites (a.up x i) (a.up y i) := rfl

variable [SheetAPI] [ForkAPI]
variable (hc : a.Clear) {J : ℝ} (hJ : 0 < J)
    {x : T.Raw A} {x' : T.Raw B} {y : T.Raw D} {y' : T.Raw E}
    (hx : x.Supported) (hx' : x'.Supported) (hy : y.Supported) (hy' : y'.Supported)
include hc hJ hx hx' hy hy'

theorem sum (h : A.Same B) (k : D.Same E) (f : Mor A.obj D.obj) (g : Mor B.obj E.obj) :
    a.Eprice (x.sum h x') (bip.map f g) (y.sum k y') J =
      a.Eprice x f y J + a.Eprice x' g y' J := by
  apply tendsto_nhds_unique (a.tends_spark hc hJ ..)
  apply ((a.tends_spark hc hJ x f y).add (a.tends_spark hc hJ x' g y')).congr'
  filter_upwards [a.support hx, a.support hx', a.support hy, a.support hy',
    a.band_pos hc hJ, over_map K f g] with i x1 x2 y1 y2 pos e
  rw [a.rebate_eq h.left,a.rebate_eq h.right,←add_mul,dn_sum,up_sum,e]
  symm
  congr 1
  exact spark_sum (a.law i) (a.side i) ⟨_,i.zero_mem⟩ x1.1 x2.1 y1.2 y2.2 rfl pos _ _

theorem face (h : A.Same B) (k : D.Same E) (f : Mor h.sum.obj k.sum.obj)
    (tri : bip.inr ≫ₐ f ≫ₐ bip.fst = 0 ∨ bip.inl ≫ₐ f ≫ₐ bip.snd = 0) :
    a.Eprice x (bip.inl ≫ₐ f ≫ₐ bip.fst) y J +
      a.Eprice x' (bip.inr ≫ₐ f ≫ₐ bip.snd) y' J ≤
      a.Eprice (x.sum h x') f (y.sum k y') J := by
  apply le_of_tendsto_of_tendsto
    ((a.tends_spark hc hJ ..).add (a.tends_spark hc hJ ..)) (a.tends_spark hc hJ ..)
  filter_upwards [a.support hx, a.support hx', a.support hy, a.support hy',
    a.band_pos hc hJ,over_inl_fst K f,over_inl_snd K f,over_inr_fst K f,over_inr_snd K f,
    over_zero K B.obj D.obj,over_zero K A.obj E.obj] with i x1 x2 y1 y2 pos ll lr rl rr z z'
  rw [a.rebate_eq h.left,a.rebate_eq h.right,←add_mul,dn_sum,up_sum,ll,rr]
  apply mul_le_mul_of_nonneg_right _ zero_le
  apply spark_face (a.law i) (a.side i) ⟨_,i.zero_mem⟩ x1.1 x2.1 y1.2 y2.2 rfl pos
  rw [←lr,←rl]
  rcases tri with e|e
  · left; rw [e,z]
  · right; rw [e,z']

end Scenario
end OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal
