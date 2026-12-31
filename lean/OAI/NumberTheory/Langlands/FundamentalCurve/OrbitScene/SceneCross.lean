module

public import OAI.NumberTheory.Langlands.SceneSupport
import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.Between.GaugeCross
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.ContactLaw.SupportLaw

/-! Markers distinguish tangents by contact order. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.OrbitScene

open ArithmeticIntersections Arith Profile
open scoped NNReal ENNReal

variable {B : Base} [B.R.NeutralTensor] {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
    {L : ℝ} {t : Tape B.P L}
    {l : t.Label G} {m : PrimeMotion B.P G} (h : OrbitScene l m)
    {v : B.R.Place} (hf : m.FiniteDepth v)
    {a b : Profile G}

include h hf

open Filter Topology in
theorem marker_approx [SlopeKit B.R] (ha : a.ContactTest)
    {e : v.Eval} {D : ℝ≥0∞} (hlt : m.contactDepth e a < D) :
    ∃ (g : Gauge m.H) (u : v.Eval → ℝ),
      ENNReal.ofReal (u e) < D ∧ 0 ≤ u e ∧
      ∀ d, g.Between (m.horiz false).realize.toTMap d (m.contactDepth d a).toReal (u d) := by
  obtain ⟨c, hc, hgap⟩ := ha.cover_gap
  have ht : Tendsto (fun ε : ℝ≥0 => m.contactDepth e a + ε * m.contactDepth e c)
      (𝓝[>] 0) (𝓝 (m.contactDepth e a)) := by
    have ht₁ : Tendsto (fun ε : ℝ≥0 => (ε : ℝ≥0∞)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ENNReal.continuous_coe.tendsto (0 : ℝ≥0) |>.mono_left nhdsWithin_le_nhds
    simpa using (ENNReal.Tendsto.mul_const ht₁ (.inr (hf e c hc).ne)).const_add (m.contactDepth e a)
  obtain ⟨ε, hε, hlt⟩ := ((show ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), 0 < ε from self_mem_nhdsWithin).and (ht.eventually (gt_mem_nhds hlt))).exists
  let c' := a + ε • c
  have hc' : c'.ContactTest := ha.add (hc.smul ε)
  obtain ⟨_,_,_,ok,hpos,-,-,-,hl,hu⟩ := h.braid.marker ha hc' (hgap _ hε)
  obtain ⟨g,r,hg⟩ := h.gauge ok hpos
  refine ⟨g, fun d => (m.contactDepth d c').toReal, ?_, ENNReal.toReal_nonneg,
    fun d => h.between d ok (hg.realize h.spec.toWspLaws) r ha hl hc' hu
      ENNReal.ofReal_toReal_le (ENNReal.ofReal_toReal (hf d _ hc').ne).symm.le⟩
  refine ENNReal.ofReal_toReal_le.trans_lt ?_
  rw [h.contact.depth_add_test e ha (hc.smul ε), h.contact.depth_smul_test e hc]
  exact hlt

variable [SlopeTensor B.R] [EvalPointKit B.R] {e d : v.Eval}

theorem no_cross (ha : a.ContactTest) (hb : b.ContactTest)
    (heq : m.D.restrictSpec e.point = m.D.restrictSpec d.point)
    (hlt : m.contactDepth e a < m.contactDepth e b) :
    m.contactDepth d a ≤ m.contactDepth d b := by
  by_contra! hgt
  obtain ⟨g, u, hu, hu0, hg⟩ := h.marker_approx hf ha hlt
  obtain ⟨k, w, hw, -, hk⟩ := h.marker_approx hf hb hgt
  have hi := (m.horiz false).realize.rank_eq
  have aux {s : ℝ} {a : ℝ≥0∞} (ha : a ≠ ∞) (h : ENNReal.ofReal s < a) :
      s < a.toReal :=
    lt_of_not_ge fun hs =>
      h.not_ge ((ENNReal.ofReal_toReal ha).symm.le.trans (ENNReal.ofReal_le_ofReal hs))
  have hp := (hg e).probe_pos hi (hk e) hu0 (aux (hf e b hb).ne hu)
  have hq := (hg d).probe_le_zero hi (hk d) ENNReal.toReal_nonneg
    (aux (hf d a ha).ne hw).le
  have hprobe := congrArg (fun x : m.Spec => x (g.probe k.U.quot)) heq
  change e.point _ = d.point _ at hprobe
  rw [e.point_apply, d.point_apply] at hprobe
  exact (hp.trans_eq hprobe).not_ge hq

end OAI.NumberTheory.Langlands.FundamentalCurve.OrbitScene
