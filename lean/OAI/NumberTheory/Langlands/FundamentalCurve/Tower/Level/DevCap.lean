module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Stream
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ScalesDegree.Translate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.SegmentSat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic

/-!
# Translation beam and cap via wire intervals
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith WireSys
open scoped Ac

lemma cap_bound {R : Arith} [R.Coherent] (X M Y : R.Bundle)
    {f : Mor M.obj Y.obj} (hf : f.Monic) {g : Mor M.obj X.obj} (hg : g.Epic)
    (hy : Y.Neutral) :
    |X.dAbs 0| ≤ X.deg - 2 * M.deg := by
  have hm := (M.dPlus_monic Y hf 0).trans ((Y.dPlus_le_dAbs 0).trans_eq
    ((Y.neutral_iff_dAbs).mp hy))
  have he := M.dNeg_epic X hg 0
  rw [abs_of_nonneg (X.dAbs_nonneg _), Bundle.dAbs, Bundle.dNeg]
  unfold Bundle.dNeg at he
  linarith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level)

lemma cap_exists (v : (L.horiz false).Valid false)
    (X : L.H.Bundle) : ∃ r, L.Cap X r := by
  obtain ⟨Y,q,h⟩ := v.generates.interval X.form
  have hr : (L.wire Y).Rational q.hi := (L.wire Y).d_ne_bot.mp
    (by rw [← Bundle.d_form]; exact h.hi)
  have hi := hr.segment_incl
  rw [← q.span_proj, ← Sq.mono_seq_epi] at h
  obtain ⟨f,-,hf⟩ := (Bundle.segment_mono_iff ..).mp hi
  obtain ⟨g,-,hg⟩ := (Bundle.segment_epi_iff ..).mp (hi.seq_iff.mp h)
  exact ⟨_,Y,_,f,g,hf.monic,hg,rfl⟩

public theorem dev [B.R.Coherent] [L.Zoom] (v : (L.horiz false).Valid false) :
    L.Dev where
  cap := cap_exists L v
  tr := by
    rintro X _ ⟨Y,M,f,g,hf,hg,rfl⟩ z
    let m := L.D.translate false z
    refine ⟨Y,(trM z).bundle M,_,_,
      (m.exactC.map_monic hf).seq (m.ciso Y).hom_monic,m.exactC.map_epic hg,?_⟩
    rw [(trBeam z).bundle_deg,(trBeam z).bundle_deg]
    ring
  realize := by
    rintro X _ ⟨Y,M,f,g,hf,hg,rfl⟩
    let m := (L.horiz false).realize
    have h := cap_bound (L.realizeM.bundle X) (L.realizeM.bundle M) (B.R.ofNG Y)
      ((m.exactC.map_monic hf).seq (m.ciso Y).hom_monic) (m.exactC.map_epic hg)
      (B.R.neutral_ofNG Y)
    simpa [L.realizeBeam.bundle_deg] using h

public theorem zoom [BasedLiftAPI false] [BasedTestAPI] [BasedUniqueAPI]
    (v : (L.horiz false).Valid false) (h : L.D.ScalesDegree) :
    L.Zoom where
  trBeam z := {
    between := trBetween z
    rp := zero_lt_one
    cp := z.scale_pos
    rank P := by rw [one_mul]; exact h.translate_rank v z P
    deg X := by
      simpa only [one_mul,mul_zero,zero_mul,add_zero] using! h.translate_deg v z X
  }
