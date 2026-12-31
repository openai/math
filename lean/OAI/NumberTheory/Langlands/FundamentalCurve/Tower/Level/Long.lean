module

public import OAI.NumberTheory.Langlands.FundamentalCurve.OrbitsCompactAPI
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.Orbit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalOn
import OAI.NumberTheory.Langlands.TraceProbe
import OAI.NumberTheory.Langlands.FundamentalCurve.Length
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionPart

/-!
# Uniform long windows

Full support and equicontinuity under shifts extend almost-everywhere
long-window convergence to everywhere. Then compactness, using generic
as the only possible boundary point.
-/

section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith Filter Topology _root_.MeasureTheory Set

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level)
    [L.CompactLaws] [SlopeKit B.R] [TotalOnKit B.R]
    (hc : L.D.Equicont)

include hc

omit [SlopeKit B.R] in
lemma short_some (X : L.H.C) [IsTorsion X] (x : L.CompactPt)
    {ε : ℝ} (hε : 0 < ε) : ∃ t, 0 < t ∧ x.trace X t / t < ε := by
  let i := (L.horiz false).realize.toMap
  have : IsTorsion (i.c X) := B.R.rk_eq_zero.mp
    ((B.R.rank_iso (i.fiber.app _)).trans ((i.rank_eq _).trans (IsTorsion.rk_eq _)))
  obtain ⟨U, hU, ho, h1⟩ := mem_nhds_iff.mp (hc.small X (ε/2) (by positivity))
  have hd := Measure.dense_of_ae ((B.compact x.label).loss_lt_top_ae (i.c X))
  obtain ⟨e, ⟨z, hz, he⟩, hf⟩ := hd.inter_open_nonempty _ (((x.isOpenMap_orbit U ho).preimage
    (L.continuous_compactPt x.label))) ⟨x.eval, 1, h1, by simp⟩
  let M := (e.loss (i.c X)).toReal
  obtain ⟨d, hd⟩ := exists_gt (M / (ε/2))
  have hd0 : 0 < d := lt_of_le_of_lt (by unfold M; positivity) hd
  have hy : (z • x).trace X d / d < ε/2 := by
    rw [show z • x = _ from he, L.trace_compactPt, div_lt_iff₀ hd0]
    have hb : e.trace (i.c X) d ≤ M :=
      (ENNReal.ofReal_le_iff_le_toReal hf.ne).mp (e.trace_le_loss ..)
    exact hb.trans_lt ((div_lt_iff₀' (by positivity)).mp hd)
  have ht := mul_pos z.scale_pos hd0
  refine ⟨_, ht, ?_⟩
  have hs : |x.trace ((L.D.translate false z).c X) (z.scale*d) / (z.scale*d) -
      x.trace X (z.scale*d) / (z.scale*d)| < ε/2 :=
    hU hz _ (traceProbe x.eval i ht)
  rw [x.trace_translate, mul_div_mul_left _ _ z.scale_pos.ne', abs_lt] at hs
  linarith

variable [HavePointCore]

omit hc [HavePointCore] [SlopeKit B.R] [TotalOnKit B.R] in
lemma compact_or_generic (x : Point L.H) (hx : x ∈ closure (range CompactPt.point)) :
    x ∈ range CompactPt.point ∨ x.IsGeneric := by
  by_cases h : x.IsGeneric
  · exact Or.inr h
  let y : L.Pt := ⟨x, h⟩
  have ho := WireSys.SubRightAct.Pt.embedding.isOpenMap _ (L.open_ptOrbit y)
  obtain ⟨_, ⟨_, ⟨z, rfl⟩, rfl⟩, c, hc⟩ :=
    mem_closure_iff.mp hx _ ho ⟨_, MulAction.mem_orbit_self y, rfl⟩
  have he : c.pt = z • y := WireSys.SubRightAct.Pt.injective hc
  exact Or.inl ⟨z⁻¹ • c, congrArg WireSys.SubRightAct.Pt.toPoint
    (show z⁻¹ • c.pt = y by rw [he, inv_smul_smul])⟩

lemma torsion_long (X) [IsTorsion X] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ x : L.CompactPt, x.trace X t / t < ε := by
  let U (t : Ioi (0 : ℝ)) := {y : Point L.H | y X < ε} ∪
    CompactPt.point '' {x : L.CompactPt | x.trace X t / t < ε}
  have ho (t) : IsOpen (U t) :=
    (isOpen_lt (Point.continuous_apply X) continuous_const).union
      (CompactPt.isOpenEmbedding_point.isOpenMap _ (isOpen_lt
        (((L.continuous_trace X).comp (continuous_id.prodMk continuous_const)).div_const _)
        continuous_const))
  have hm : Monotone U := fun s t hst => union_subset_union_right _
    (image_mono fun x hx => (x.antitoneOn_trace_div X s.2 t.2 hst).trans_lt hx)
  have hu : closure (range CompactPt.point) ⊆ ⋃ t, U t := by
    intro y hy
    rcases compact_or_generic L _ hy with ⟨x, rfl⟩|hg
    · obtain ⟨t,ht,h⟩ := short_some L hc X x hε
      exact mem_iUnion.mpr ⟨⟨t,ht⟩, Or.inr ⟨_, h, rfl⟩⟩
    · exact mem_iUnion.mpr ⟨⟨1, mem_Ioi.mpr zero_lt_one⟩, Or.inl
        (((hg X).trans (IsTorsion.rk_eq _)).trans_lt hε)⟩
  obtain ⟨s, hs⟩ := isClosed_closure.isCompact.elim_directed_cover U ho hu hm.directed_le
  filter_upwards [eventually_ge_atTop (s : ℝ)] with t ht x
  have ht0 : 0 < t := s.2.trans_le ht
  rcases hs (subset_closure (mem_range_self x)) with h|⟨y, h, hy⟩
  · exact (x.trace_div_bounds X ht0).2.trans_lt h
  · obtain rfl := CompactPt.point_injective hy
    exact (y.antitoneOn_trace_div X s.2 ht0 ht).trans_lt h

public theorem longWindow_of : L.LongWindow := by
  constructor
  intro X ε hε
  let U := L.H.tors X
  filter_upwards [torsion_long L hc U.obj hε, eventually_gt_atTop 0] with t ht ht0 x
  have h := traceProbe x.eval (L.horiz false).realize.toMap ht0
  change IsProbe (fun Y => x.trace Y t / t) 1 at h
  rw [abs_of_nonneg (sub_nonneg.mpr (x.trace_div_bounds X ht0).1),
    L.H.rk_exact U.short, IsTorsion.rk_eq, zero_add, sub_lt_iff_lt_add]
  exact (h.read.short_le U.short).trans_lt
    (add_lt_add_of_lt_of_le (ht x) ((h.bundle _).trans (one_mul _)).le)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
end
