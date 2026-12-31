module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.KernelReduce
public import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveAPI
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RkLength
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSat

/-!
# Collision degree via reduced width
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith _root_.MeasureTheory Filter TimeGroup
open scoped Ac

private theorem bill {R : Arith} {A : R.Bundle} (ha : A.Neutral) {x y : A.Cut}
    (hx : A.Clear x) (hy : A.Rational y)
    (hr : A.rank + Ranked.rk (x ⊓ y) = Ranked.rk x + Ranked.rk y) :
    R.rk (A.sat x ⊔ A.sat y).quot = 0 ∧
      R.deg (A.sat x ⊔ A.sat y).quot = (A.d (x ⊓ y)).toReal - (A.d y).toReal := by
  have hd := R.deg_sup_add_deg_inf (A.sat x) (A.sat y)
  have hs := R.rk_sup_add_rk_inf (A.sat x) (A.sat y)
  have h := hx.asRat
  have hxy := h.inf hy
  rw [← h.sat_inf hy] at hd hs
  constructor
  · rw [R.rk_quot,← A.rank_eq_rk,sub_eq_zero]
    rw [← A.rank_fiber (A.sat x),← A.rank_fiber (A.sat y),← A.rank_fiber (A.sat (x ⊓ y)),
      hxy.fiber_sat,h.fiber_sat,hy.fiber_sat] at hs
    exact add_right_cancel (hr.trans hs.symm)
  · rw [R.deg_quot,hy.d_eq,hxy.d_eq,EReal.toReal_coe,EReal.toReal_coe]
    have e : R.deg (A.sat x).obj = 0 := EReal.coe_eq_coe_iff.mp (h.d_eq.symm.trans hx)
    have z : R.deg A.obj = 0 := ha.deg
    linarith


namespace Atlas

variable {B : Base} [B.Valid] [B.R.Ambient] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K]
    {J : Type} [Finite J] {y i : J} {X : B.R.N}
    [LevelSourceAPI] [KernelAPI] [GammaAPI]
    (A : T.Atlas) [A.Valid] {w : ℝ} (hw : 0 ≤ w)
    [ActiveAPI] (e : T.Active y) [e.Valid]

omit [KernelAPI] [GammaAPI] in
theorem kernel_rat_active {u : Profile T.K}
    (hu : (A.tape.T w).Rational (A.label.kernel w u)) :
    (e.F.bundle _).Rational (e.cut (A.kernel y hw u)) := by
  rw [← Bundle.d_ne_bot, e.d_cut,A.d_kernel]
  exact Bundle.d_ne_bot.mpr hu

variable [e.R.Coherent]

theorem budget {x u : Profile T.K}
    (hi : i ≠ y)
    (hu : ∃ f : Profile T.K, LowerSemicontinuous f ∧ f.toFun =ᵐ[kappa T.K] u.toFun)
    (hx : x.mass + u.mass ≤ w)
    (h : (A.tape.T w).Rational (A.label.kernel w u)) :
    let U := e.F.bundle (A.wire hw)
    let M := (U.sat (e.cut (A.kernel i hw x)) ⊔ U.sat (e.cut (A.kernel y hw u))).quot
    e.R.rk M = 0 ∧
      e.R.deg M =
        ((A.tape.T (w-x.mass)).d (A.label.kernel (w-x.mass) u)).toReal -
          ((A.tape.T w).d (A.label.kernel w u)).toReal := by
  dsimp only
  have hr : 0 ≤ w - x.mass := by linarith [u.mass_nonneg]
  obtain ⟨f,hf,he⟩ := hu
  have eq := A.degree_reduce hw hf hi hr e
  rw [A.kernel_congr_ae _ _ he, A.kernel_congr_ae _ _ he] at eq
  rw [← A.d_kernel y hr, ← A.d_kernel y hw,
    ← e.d_cut, ← e.d_cut, ← eq, inf_comm]
  have inf : e.cut (A.kernel i hw x ⊓ A.kernel y hw u) =
      e.cut (A.kernel i hw x) ⊓ e.cut (A.kernel y hw u) := e.emb.app_inf ..
  rw [inf]
  refine bill (e.neutral_bundle _) ((e.clear_iff _).mpr ?_)
    (A.kernel_rat_active hw e h) ?_
  · rw [A.kernel_axis]
    exact T.axis_const hi.symm _
  have eq {X} (p : (T.prod J).pred X) : Ranked.rk (e.cut p) = Ranked.rk p := e.emb.rk_app _
  have hm := A.rk_kernel_of_le i hw (f := 0) (by simpa using hw)
  rw [A.kernel_zero] at hm
  change (T.prod J).mass _ = _ at hm
  rw [e.emb.mass_eq, wireOver, TFun.wireSys, WireSys.mass_pull, WireSys.mass_ofCategory,
    Profile.mass_zero] at hm
  change (e.F.bundle _).rank = _ at hm
  rw [← inf,eq,eq,eq,A.rk_kernel_pair hi,max_eq_left (sub_nonneg.mpr hx),
    A.rk_kernel_of_le _ _ (sub_nonneg.mp hr), A.rk_kernel_of_le _ _ (f := u)
      (by linarith [x.mass_nonneg]),hm]
  ring

end Atlas
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
