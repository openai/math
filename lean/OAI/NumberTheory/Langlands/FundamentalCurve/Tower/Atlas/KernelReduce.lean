module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.AxisDiagonal
public import OAI.NumberTheory.Langlands.FundamentalCurve.GammaAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic
import OAI.NumberTheory.Langlands.Degree.CapacityRecovery

/-!
# Capacity and degree with horizontal prior
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith _root_.MeasureTheory Filter TimeGroup
open scoped Ac

namespace Atlas
open WireSys

variable {B : Base} [B.Valid] [B.R.Ambient] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K]
    {J : Type} [Finite J] {y i : J} {X : B.R.N}
    [LevelSourceAPI] [KernelAPI] [GammaAPI]
    (A : T.Atlas) [A.Valid] {w : ℝ} (hw : 0 ≤ w)
    {x u : Profile T.K} (hu : LowerSemicontinuous u)

include hu

private theorem gamma_reduce (hi : i ≠ y) (hr : 0 ≤ w - x.mass)
    {v : ℝ} (hv : 0 ≤ v) :
    Ranked.rk (A.Γ y hv (A.kernel y hw u ⊓ A.kernel i hw x)) =
      Ranked.rk (A.Γ y hv (A.kernel y hr u)) := by
  have e {w} (hw : 0 ≤ w) : A.Γ y hv (A.kernel y hw u) =
      T.axis i (A.unaryDiagonal hv hw u.dual) := A.braid_sections_kernel hw hv y i hu
  have g := A.gammaLaws y hv
  rw [g.inf,e,e,kernel_axis,g.of_const (T.axis_const hi.symm _),
    ← Emb.app_lcyl, ← RawPP.Hom.app_inf, Emb.rk_app, Emb.rk_app,
    ← T.D.sub.incl.rk_app, RawPP.Hom.app_inf, Emb.app_lcyl,
    wires_lcyl]
  let hs := A.isTape.source_good.sectionLaws
  have hc := hs.core_ker hv u.dual
  exact (hs.rk_prior hw hc x).trans (hs.rk_sections hr hc).symm


theorem degree_reduce (hi : i ≠ y) (hr : 0 ≤ w - x.mass)
    (e : T.Active y) [e.Valid] [e.R.Coherent] :
    (e.F.bundle _).d (e.cut (A.kernel y hw u ⊓ A.kernel i hw x)) =
      (e.F.bundle _).d (e.cut (A.kernel y hr u)) := by
  refine tendsto_nhds_unique ((e.F.bundle _).degree.tendsto_capacity_sub _)
    (((e.F.bundle _).degree.tendsto_capacity_sub _).congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with v hv
  have g := A.gamma_reduce hw hu hi hr hv
  rw [(A.gammaLaws y hv).rank e,(A.gammaLaws y hv).rank e] at g
  have eq {X} (p : (T.prod J).pred X) : Ranked.rk (e.cut p) = Ranked.rk p := e.emb.rk_app _
  rw [mul_left_cancel₀ A.tapeValid.mult_pos.ne' g,eq,eq,rk_kernel_pair _ hi.symm,
    rk_kernel,sub_sub,add_comm u.mass]

end Atlas
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
