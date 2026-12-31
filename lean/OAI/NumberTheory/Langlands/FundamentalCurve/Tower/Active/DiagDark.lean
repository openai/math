module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.PenaltyActiveFocus
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.NearDark
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Diagonal.ApproxThrough
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSat
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.KernelBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.PenaltySection

/-!
# Diagonal masks near-through
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active

open ArithmeticIntersections Arith Filter
open scoped Ac

variable [ActiveTapeAPI] {B : Base} [B.Valid] [B.R.NeutralTensor]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    {J : Type} [Finite J] {y i : J}
    (e : T.Active y) [e.Valid]
    (A : T.Atlas) [A.Valid] {w : ℝ}

theorem kernel_clear (hi : i ≠ y) (hw : 0 ≤ w) (p : Profile T.K) :
    (e.F.bundle (A.wire hw)).Clear (e.cut (A.kernel i hw p)) :=
  (e.clear_iff _).mpr (A.kernel_const hi hw p)

namespace Diagonal

variable {e} (d : e.Diagonal) [d.Good] (A : T.Atlas) [A.Valid]

theorem nearDark (hi : i ≠ y) (hw : 0 < w) (p : Profile T.K) :
    (e.atlas A).label.source.NearDark (A.label.source.focusing w 1) w
      (d.negative i hi p)
      ((e.F.bundle (A.wire hw.le)).sat (e.cut (A.kernel i hw.le p))) := by
  have hx := e.kernel_clear A hi hw.le p
  have ha := e.neutral_bundle (A.wire hw.le)
  refine ⟨(d.lines i hi).negative_le _, hx.sat_neutral ha, ?_⟩
  intro ε he
  have hm := A.tapeValid.mult_pos
  obtain ⟨q, b, hpq, hbp, hmass, ht⟩ := d.approx_through i hi A p hw
    (lt_min he (div_pos he hm))
  have hy := e.kernel_clear A hi hw.le q
  filter_upwards [ht.filter_mono (A.label.source.focusing_one_le_thin w),
    e.eventually_rational_kernel A hw.le 1] with f hf hr
  refine ⟨d.negative i hi b, _, (d.lines i hi).negative_anti hbp, (d.lines i hi).negative_le _,
    ?_, ?_, hy.sat_neutral ha, ?_, ?_⟩
  · rw [Lines.deg_negative, Lines.deg_negative, neg_sub_neg]
    exact (sub_le_sub_right (Profile.mass_le_mass hpq) _).trans (hmass.trans (min_le_left ..))
  · exact (hy.asRat.sat_le_sat hx.asRat).mpr
      (e.emb.app_le_app.mpr (A.kernel_antitone i _ hpq))
  · rw [hx.asRat.rk_at_sat, hy.asRat.rk_at_sat]
    change rk (e.emb _) - rk (e.emb _) ≤ ε
    rw [WireSys.Emb.rk_app, WireSys.Emb.rk_app, A.rk_kernel, A.rk_kernel, ← mul_sub,
      ← le_div_iff₀' hm]
    refine le_trans ?_ (hmass.trans (min_le_right ..))
    rw [sub_le_iff_le_add]
    apply max_le
    · linarith [Profile.mass_le_mass hbp, le_max_left (w - q.mass) 0]
    · exact add_nonneg (sub_nonneg.mpr (Profile.mass_le_mass (hbp.trans hpq))) (le_max_right ..)
  · have h := hf w le_rfl hw.le hr
    rw [e.cut_kernel] at h
    exact h

end Diagonal
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active
