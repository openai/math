module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ProductJet
public import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveAPI
public import OAI.NumberTheory.Langlands.SheetSmoothing
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.GenericAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open Filter ArithmeticIntersections Arith
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {y : J}
    {X Y : B.R.N}

variable [ActiveAPI] [B.Valid] [T.Valid]

namespace Active
variable (e : T.Active y) [e.Valid]

private theorem model_coherent : Coherent e.model.R := e.regular.coherent
attribute [local instance] model_coherent

private theorem deg (x : (T.prod J).pred X) :
    e.model.degree X x = T.d y x := e.d_cut x

private theorem high (x : (T.prod J).pred X) (k) :
    (e.model.degree X).High x k ↔ T.SlopeLower y x k := by
  simp only [Degree.High, SlopeLower, deg]

theorem slopeLower_cut_iff (x : (T.prod J).pred X) (k) :
    Jet.SlopeLower (e.model.bundle X) (e.cut x) k ↔ T.SlopeLower y x k := by
  exact (e.model.high_cut_iff e.regular.optimized x k).trans (e.high x k)

open Degree.Nudge in
private theorem smooth_from (e : T.Active y) [e.Valid] (X) : T.CanSmooth y X := by
  let D := e.model.degree X
  refine ⟨fun n => point D n,
    fun x => tendsto_nat D x (e.regular.dense X), fun _ => monotone .., ?_, ?_⟩
  · intro n x
    apply (e.high ..).mp
    simpa only [NNReal.coe_natCast] using Degree.Nudge.high D n x
  · intro n x v hv
    refine Degree.Nudge.commute D n x (fun z => T.act v z) ?_ (fun _ _ => (T.act v).app_le_app.mpr)
      (fun x y => (T.act v).dist_app x y) ?_
    · exact fun z => ⟨T.act v⁻¹ z, by dsimp only; rw [← T.act_mul,inv_mul_cancel,T.act_one]; rfl⟩
    · intro z; simp only [D, deg, T.d_act, hv, EReal.coe_one, one_mul]

end Active

theorem smooth_exists (T : Tower B) [T.Valid] (y : J) (X) : T.CanSmooth y X :=
  (T.active y).smooth_from X

theorem lower_below {x : (T.prod J).pred X} (hx : T.d y x ≠ ⊥) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ≤ x, dist z x < ε ∧ ∃ k, T.SlopeLower y z k := by
  let e := T.active y
  have := e.model_coherent
  obtain ⟨z,zx,dzx,k,hk⟩ := (e.model.degree X).exists_high_below x (by rwa [e.deg]) hε
  exact ⟨z,zx,dzx,k,(e.high ..).mp hk⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
