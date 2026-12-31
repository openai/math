module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Stands
import OAI.NumberTheory.Langlands.FundamentalCurve.IntrinsicProof

/-! Compact cells of a stage. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand

open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

open Tower.Level
variable [Grid L]

lemma cheap_home [SlopeTensor B.R] (p : Set L.Pt → B.R.Place) (x : L.CompactPt)
    (e : p (track x.pt) = B.compact x.label)
    (w : (B.compact x.label).weight = 1) : Cheap p (track x.pt) := by
  intro s ε hs he
  obtain ⟨g,h⟩ := L.tight x.label hs (lt_add_of_pos_right s he)
  refine ⟨g,?_,?_⟩
  · have k := Gauge.Tight.cost (i := (realizer L).toMap) h (add_pos hs he).le
    rw [w, div_one] at k
    rw [Gauge.mass, e, w, mul_one]
    exact (div_le_iff₀ g.pos).mpr k
  intro z U c k
  have m : (U ∩ track x.pt).Nonempty := by
    obtain ⟨y,hy⟩ := c.nonempty
    obtain ⟨v,hv⟩ := k hy
    change v • x.pt = z • y at hv
    exact ⟨y,hy,z⁻¹ * v, by dsimp; rw [mul_smul,hv,inv_smul_smul]⟩
  have ha : ¬ Away x.pt := not_not_intro x.compact
  rw [((c.track_form m).resolve_right (fun t => ha t.1)).2, e]
  intro d
  obtain ⟨d',k'⟩ : z • L.compactPt x.label d ∈ range (L.compactPt x.label) := by
    rw [L.range_compactPt]
    simp
  erw [← L.trace_compactPt, CompactPt.trace_translate, ← k', L.trace_compactPt,
    (h.between d').lower, max_eq_left hs.le]
  exact (mul_left_comm ..).le

lemma fits_home [EvalPointKit B.R] (x : L.CompactPt)
    (w : (B.compact x.label).weight = 1) :
    ∃ A : Lens L (B.compact x.label), A.Fits (track x.pt) := by
  have hp : Continuous (CompactPt.pt (L := L)) := CompactPt.isOpenEmbedding_pt.continuous
  have hc := L.continuous_compactPt x.label
  refine ⟨⟨_,hp.comp hc,?_⟩,?_⟩
  · intro d X
    change (L.compactPt x.label d).point X = _
    rw [L.point_compactPt]
    exact d.point_apply _
  · rw [Lens.Fits, eta_on_track, compact_orbitLaw, Place.rawLaw, w, ENNReal.ofReal_one, one_smul,
      compactLaw_eq_map]
    exact (Measure.map_map hp.measurable hc.measurable).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand
