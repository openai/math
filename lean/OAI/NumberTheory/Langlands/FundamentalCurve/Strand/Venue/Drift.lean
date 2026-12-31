module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Fray

/-! Profiles across a map respecting lengths. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

variable {D : Venue L}

open Filter _root_.Topology

variable {B' : Base} [B'.R.NeutralTensor] {T' : Tower B'} {M : T'.Level}
    {E : Venue M} {φ : M.Pt → L.Pt}

lemma pulled {p} (h : InCone (eta L) p) (m : MeasurePreserving φ (eta M) (eta L)) :
    InCone (eta M) (p ∘ φ) :=
  ⟨fun _ => h.nonneg _,m.integrable_comp_of_integrable h.integrable⟩

namespace Represents

variable [SlopeTensor B'.R] {F : AF L.H.C M.H.C} {c : ℝ}
    {f : ℕ → Gauge L.H} {g : ℕ → Gauge M.H} {p : L.Pt → ℝ}

lemma scale (h : D.Represents f p) (P : D.Heights)
    (m : MeasurePreserving φ (eta M) (eta L))
    (hc : 0 < c) (b : Gauge.Fare F c)
    (e : ∀ x X s, E.trace x (F X) (c*s) = c * D.trace (φ x) X s)
    (t : Gauge.TakenSeq F f g) :
    E.Represents g (fun x => c * p (φ x)) := by
  refine ⟨b.effective h.1 (fun n => b.sent (t n)), (pulled h.2.1 m).smul hc.le, ?_⟩
  have k := h.2.2.const_mul c
  rw [mul_zero] at k
  refine k.congr fun n => ?_
  have v := b.sent (t n)
  have meas : Measurable (D.depth (f n)) :=
    (P.meas_total _).ennreal_toReal.div_const _
  rw [← m.map_eq,integral_map m.measurable.aemeasurable,← integral_const_mul]
  · refine integral_congr_ae (.of_forall fun x => ?_)
    have tot : E.total x (g n).U.quot = ENNReal.ofReal c * D.total (φ x) (f n).U.quot := by
      change (⨆ s, ENNReal.ofReal (E.trace _ _ s)) =
        ENNReal.ofReal c * (⨆ s, ENNReal.ofReal (D.trace _ _ s))
      have surj : Function.Surjective (fun s => c*s) :=
        fun y => ⟨y/c,mul_div_cancel₀ _ hc.ne'⟩
      rw [← surj.iSup_comp, ENNReal.mul_iSup]
      exact iSup_congr fun s => by rw [← E.trace_iso x v.iso.some,e,ENNReal.ofReal_mul hc.le]
    dsimp
    rw [depth,depth,v.rank,tot,ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le,mul_div_assoc,
      ← mul_sub,abs_mul,abs_of_pos hc]
  · rw [m.map_eq]
    exact (meas.aestronglyMeasurable.sub h.2.1.integrable.aestronglyMeasurable).norm

lemma transfer (h : D.Represents f p) (P : D.Heights)
    (m : MeasurePreserving φ (eta M) (eta L))
    (b : Gauge.Fare F 1)
    (e : ∀ x X s, E.trace x (F X) s = D.trace (φ x) X s)
    (t : Gauge.TakenSeq F f g) :
    E.Represents g (p ∘ φ) := by
  simpa [Function.comp_def] using h.scale P m zero_lt_one b (by simpa) t

end Represents
end OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
