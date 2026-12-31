module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Match.IsoPoint
public import OAI.NumberTheory.Langlands.FundamentalCurve.Area.Pool
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Drift

/-! Compare lengths and depth profiles by area budgets. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand

open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
variable {B' : Base} [B'.R.NeutralTensor] {T' : Tower B'} {M : T'.Level}



variable {D : Venue L} {E : Venue M}

lemma Venue.Laws.area (d : D.Laws) {V} (c : Cell V) :
    Area.Funded (realizer L).toMap (D.spot V) := by
  intro s t hs hst
  obtain ⟨g,k,h⟩ := d.budget c hs (sub_pos.mpr hst)
  rw [Gauge.mass, add_sub_cancel, d.real_weight c, div_le_iff₀ g.pos] at k
  refine ⟨g, fun a => ?_, ?_⟩
  · have i := h _ (d.onto c ▸ mem_range_self a)
    rwa [d.read c] at i
  · rwa [div_le_iff₀ (D.spot V).weight_pos, mul_right_comm]

lemma Venue.Plays.law_map (d : D.Plays) {V} (c : Cell V) :
    (D.spot V).law.map (D.inlet V) =
      (ENNReal.ofReal (D.spot V).weight)⁻¹ • (eta L).restrict V := by
  rw [← d.imageLaw c, Venue.law, Measure.map_smul _ (d.cont c).aemeasurable, smul_smul,
    ENNReal.inv_mul_cancel (by exact (ENNReal.ofReal_pos.mpr (D.spot V).weight_pos).ne')
      ENNReal.ofReal_ne_top, one_smul]

namespace Match

open MeasureTheory.Langlands

variable {F : TFun L.H.C M.H.C} {z : L.Z ≃ₜ* M.Z}
  (h : Match F z) (d : D.Laws) (e : E.Laws)
  [Grid L]
  (p : Folds h.points z.symm)

include d e p

lemma couple {V} (c : Cell V) :
    Area.Couple F (realizer L).toMap (realizer M).toMap
      (D.spot V) (E.spot (h.points ⁻¹' V))
      (D.inlet V) (h.points ∘ E.inlet (h.points ⁻¹' V)) := by
  have u := p.cell_pre c
  have wt : (E.spot (h.points ⁻¹' V)).weight = (D.spot V).weight := by
    rw [← d.real_weight c, ← e.real_weight u, Measure.real, Measure.real,
      p.preserving.measure_preimage c.measurable.nullMeasurableSet]
  refine ⟨h.we, d.area c, e.area u, wt, d.cont c, p.cont.comp (e.cont u),
    ?_, ?_, ?_, ?_⟩
  · rw [d.onto c, range_comp, e.onto u, h.points.image_closure,
      image_preimage_eq _ h.points.surjective]
  · rw [mapOrZero_eq_map (d.cont c).aemeasurable,
      mapOrZero_eq_map (p.cont.comp (e.cont u)).aemeasurable, d.law_map c, ← Measure.map_map p.cont.measurable (e.cont u).measurable,
      e.law_map u, Measure.map_smul _ p.cont.aemeasurable, wt,
      ← Measure.restrict_map p.cont.measurable c.measurable,
      p.preserving.map_eq]
  · intro a b hab Y
    rw [← d.slope_read c, ← e.slope_read u, d.at_zero, e.at_zero, hab]
    rfl
  · intro a b hab Y t
    rw [← e.read u, ← e.read u, h.points.injective hab]

variable [SlopeTensor B.R] [SlopeTensor B'.R]

lemma agreement : Agreement D E F h.points := by
  have tr (x X s) : E.trace x (F X) s = D.trace (h.points x) X s := by
    obtain ⟨V,c,hx⟩ := cell_cover (h.points x)
    have u := p.cell_pre c
    obtain ⟨a,ha⟩ : h.points x ∈ range (D.inlet V) :=
      (d.onto c).symm ▸ subset_closure hx
    obtain ⟨b,rfl⟩ : x ∈ range (E.inlet (h.points ⁻¹' V)) :=
      (e.onto u).symm ▸ subset_closure (s := h.points ⁻¹' V) hx
    rw [← ha, d.read c, e.read u]
    exact (h.couple d e p c).trace ha X s
  exact ⟨h.point, p.preserving, tr, h.fare.takes,
    fun r => r.transfer d.toHeights p.preserving h.fare tr⟩

end Match

lemma compare [HaveCompact] [HaveSpectrum]
    [B.Valid] [T.Valid] [B'.Valid] [T'.Valid] [SecondCountableTopology T.K]
    [SlopeTensor B.R] [SlopeTensor B'.R]
    {F : TFun L.H.C M.H.C} {z : L.Z ≃ₜ* M.Z}
    (h : Match F z) (d : D.Laws) (e : E.Laws) :
    ∃ φ, Agreement D E F φ :=
  ⟨_, h.agreement d e (h.folds L.structured.acts M.structured.acts)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand
