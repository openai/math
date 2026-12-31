module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.CompactKernel
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.WireSys.Estimates
import OAI.NumberTheory.Langlands.RankedLimit
import OAI.NumberTheory.Langlands.FundamentalCurve.CompactDates
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.TangentBasic
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Slab
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BarInduction

/-! Endomorphism and radix transport for tangent kernels. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

theorem Arc.Transport.pre_kernel
    {C : Ac.{0}} [Tensor C] {S : WireSys C} {T : NNReal → C}
    {Ω : Type} {d : Ω → ℝ} {w v : NNReal}
    [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {j : Arc S T Ω} {ρ : Mor (T w) (T v)}
    (h : j.Transport ρ d) (hw : j.Packet μ w d) (hv : j.Packet μ v d) :
    S.pre ρ (j.kernel v d) = j.kernel w d := by
  have e := h.den_pre hw hv (tUnit C)
  rw [Arc.den, Arc.den, ← TensorPP.lcyl_pre] at e
  have hm : 0 < S.mass (tUnit C) := by rw [S.mass_unit]; exact zero_lt_one
  exact le_antisymm ((S.lcyl_le_lcyl_iff hm ..).mp e.le) ((S.lcyl_le_lcyl_iff hm ..).mp e.ge)

namespace Tower.Level.IsTape

variable {B : Base} [B.Valid] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
  {L : T.Level} {a : ℝ} {t : Tape B.P a} {l : t.Label L.K} (hl : L.IsTape l)
include hl

omit [T.Valid] [SecondCountableTopology T.K] in
private theorem invariant_generic
    {w : ℝ} (hw : 0 ≤ w)
    (m : Mor (t.T w).obj (t.T w).obj)
    (h : ∀ (I : Box a) (s : Set L.K) (hs : MeasurableSet s),
      ((t.T w).map _ m).push (l.kernel w (I.bar hs)) ≤ l.kernel w (I.bar hs))
    (f : Profile L.K) :
    ((t.T w).map _ m).push (l.kernel w f) ≤ l.kernel w f := by
  let n := (t.T w).map _ m
  let P (f : Profile L.K) := n.push (l.kernel w f) ≤ l.kernel w f
  have hk := hl.label.kernel_laws hl.tape hw
  have hd f g (_ : Disjoint f g) (hf : P f) (hg : P g) : P (f ⊔ g) := by
    unfold P
    rw [hk.sup]
    exact le_inf ((n.push_mono inf_le_left).trans hf) ((n.push_mono inf_le_right).trans hg)
  refine Box.cover_induction hl.tape.pos (P := P) ?_ hd f
  intro A g hg
  refine Box.bar_induction (P := P) ?_ (fun I _ => h I) (fun f g _ _ => hd f g) hg
  have hc : Continuous fun g => l.kernel w (g ⊓ A.profile) :=
    hk.continuous.comp (continuous_id'.inf continuous_const)
  let : OrderClosedTopology (t.T w).Cut := RankMetric.orderClosedTopology _
  exact isClosed_le (n.continuous_push.comp hc) hc

variable [HaveCompactArc] [B.R.NeutralTensor]

theorem invariant_tangent
    (w : NNReal) (x : L.CompactPt)
    (m : Mor (t.T w).obj (t.T w).obj)
    (h : ∀ (I : Box a) (s : Set L.K) (hs : MeasurableSet s),
      ((t.T w).map _ m).push (l.kernel w (I.bar hs)) ≤ l.kernel w (I.bar hs))
    (f : Profile L.K) :
    ((t.T w).map _ m).push (L.tanKernel x.pt l w f) ≤ L.tanKernel x.pt l w f := by
  let n : Mor (hl.wire w) (hl.wire w) := m
  have hh : L.unary.map n (hl.kernel w f) ≤ hl.kernel w f := by
    change ((t.T w).map _ m).push (L.D.sub.incl (hl.kernel w f)) ≤ L.D.sub.incl (hl.kernel w f)
    rw [hl.onWires.incl_kernel]
    exact hl.invariant_generic w.property m h f
  rw [hl.tanKernel_eq_residue]
  exact (L.compactCalendar.tangent x).inc n hh

theorem tangent_radix (x : L.CompactPt) {p} (hp : p ∈ t.uses) (hx : some p ≠ x.label)
    {w v : NNReal} (hw : w ≤ v) {f : Profile L.K} (hf : f.mass ≤ w) :
    (t.radTG p w v).pull (L.tanKernel x.pt l v f) = L.tanKernel x.pt l w f := by
  have hf' := hf.trans (NNReal.coe_le_coe.mpr hw)
  rw [hl.tanKernel_eq_arc x hf, hl.tanKernel_eq_arc x hf']
  have hj := hl.arcLaws x.label
  have e := (hj.transport (x.endDate hf) hw hp hx).pre_kernel
    (hj.shows (x.endDate hf)).toPacket (hj.shows (x.endDate hf')).toPacket
  exact congrArg L.D.sub.incl.app e

end Tower.Level.IsTape
end OAI.NumberTheory.Langlands.FundamentalCurve
