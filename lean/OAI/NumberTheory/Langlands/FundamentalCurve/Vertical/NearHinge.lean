module

public import OAI.NumberTheory.Langlands.FundamentalCurve.SurfaceHinge
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.FocusThin
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.DiagDark
import OAI.NumberTheory.Langlands.Profile.UpperLSC
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSat
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.KernelBasic

/-!
# Near-dark by leakage at given center
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J] {y : J}
    [B.Valid] [T.Valid] [SecondCountableTopology T.K] [ActiveTapeAPI]
    (A : T.Atlas) [A.Valid] [A.Unit] {w : ℝ}
    {e : T.Active y} [e.Valid]
    {d : e.Diagonal} {v : T.Z} (hd : d.Hinged v)

open Filter

include hd
theorem near_hinge {i : J} (hi : i ≠ y) (hw : 0 < w) (p : Profile T.K) :
    (e.atlas A).label.source.NearDark (A.label.source.focusing w v) w
      (d.negative i hi (hinge v p))
      ((e.F.bundle (A.wire hw.le)).sat (e.cut (A.kernel i hw.le p))) := by
  have hx := e.kernel_clear A hi hw.le p
  have ha := e.neutral_bundle (A.wire hw.le)
  let L := d.lines i hi
  refine ⟨L.negative_le _, hx.sat_neutral ha, ?_⟩
  intro ε he
  obtain ⟨q,hpq,hm,hq⟩ := p.exists_upper_lsc he
  obtain ⟨b,hbq,hb,ht⟩ := hd i hi A q (.of_forall (lowerSemicontinuous_iff.mp hq))
    w hw _ (div_pos he (scale_pos v))
  have hy := e.kernel_clear A hi hw.le q
  have hf : ∀ᶠ f in A.label.source.focusing w v, d.Through i hi A q (hinge v b) f hw.le :=
    eventually_focus (ht.mono fun _ h => h w le_rfl hw.le) A w
  filter_upwards [hf, e.eventually_rational_kernel A hw.le v] with f hf hr
  refine ⟨d.negative i hi (hinge v (p ⊓ b)), _, L.negative_anti (hinge_mono v inf_le_left),
    L.negative_le _, ?_, ?_, hy.sat_neutral ha, ?_, ?_⟩
  · rw [Lines.deg_negative,Lines.deg_negative,mass_hinge,mass_hinge,neg_sub_neg,
      ← mul_sub, ← le_div_iff₀' (scale_pos v)]
    linarith [Profile.mass_sup_add_mass_inf p b, Profile.mass_le_mass (sup_le hpq hbq)]
  · exact (hy.asRat.sat_le_sat hx.asRat).mpr
      (e.emb.app_le_app.mpr (A.kernel_antitone i _ hpq))
  · rw [hx.asRat.rk_at_sat, hy.asRat.rk_at_sat]
    change rk (e.emb _) - rk (e.emb _) ≤ ε
    rw [WireSys.Emb.rk_app,WireSys.Emb.rk_app,A.rk_kernel,A.rk_kernel,A.mult,
      one_mul,one_mul,sub_le_iff_le_add]
    exact max_le (by linarith [le_max_left (w-q.mass) 0])
      (add_nonneg he.le (le_max_right ..))
  · have h := hf.weaken (hinge_mono v (inf_le_right (a := p))) hr
    rw [e.cut_kernel] at h
    exact h
end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
