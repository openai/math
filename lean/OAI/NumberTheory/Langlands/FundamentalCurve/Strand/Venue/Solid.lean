module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Running
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Funded

/-! Package for torsion budget and pairing. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

variable {D : Venue L}


structure Budgeted (D : Venue L) : Prop extends D.Running where
  cap (X) [IsTorsion X] :
    ∫⁻ x, D.total x X ∂eta L ≤ ENNReal.ofReal (L.H.deg X)

structure Solid (D : Venue L) : Prop extends D.Budgeted, D.Funded where
  exactCap (M N : L.H.C) [IsTorsion M] [IsTorsion N] :
    ∫⁻ x, D.total x (M ⊗ₒ N) ∂eta L = ENNReal.ofReal (L.H.deg (M ⊗ₒ N))

lemma Plays.real_weight (P : D.Plays) {V} (c : Cell V) :
    (eta L).real V = (D.spot V).weight := by
  rw [Measure.real,← P.weight c,ENNReal.toReal_ofReal (D.spot V).weight_pos.le]

lemma Live.funded [Grid L] [SlopeTensor B.R] [Wind L]
    (P : D.Live) : D.Funded where
  budget c _ _ hs he := by
    obtain ⟨f,m,h⟩ := P.cheap c _ _ hs (mul_pos he c.real_pos)
    rw [add_mul,P.real_weight c]
    rw [P.real_weight c] at m
    refine ⟨f,m,?_⟩
    rw [← P.onto c]
    rintro _ ⟨e,rfl⟩
    rw [P.read c]
    exact h.deep c Subset.rfl e

lemma trace_le (D : Venue L) (x X s) :
    ENNReal.ofReal (D.trace x X s) ≤ D.total x X :=
  (D.eye x).trace_le_loss ..

lemma Heights.cont_trace (P : D.Heights) (X s) :
    Continuous fun x => D.trace x X s :=
  (P.continuous_trace X).comp (continuous_id.prodMk continuous_const)

lemma Heights.meas_total (P : D.Heights) (X) :
    Measurable (fun x => D.total x X) := by
  apply LowerSemicontinuous.measurable
  change LowerSemicontinuous (fun x => ⨆ s, ENNReal.ofReal (D.trace x X s))
  exact lowerSemicontinuous_iSup (fun s =>
    (ENNReal.continuous_ofReal.comp (P.cont_trace X s)).lowerSemicontinuous)

namespace Budgeted

variable (P : D.Budgeted)
include P

lemma finite (X) [IsTorsion X] :
    (∫⁻ x, D.total x X ∂eta L) ≠ ∞ :=
  ((P.cap X).trans_lt ENNReal.ofReal_lt_top).ne

lemma ae_finite (X) [IsTorsion X] :
    ∀ᵐ x ∂eta L, D.total x X ≠ ∞ :=
  (ae_lt_top (P.meas_total X) (P.finite X)).mono fun _ h => h.ne

lemma integrable (X) [IsTorsion X] :
    Integrable (fun x => (D.total x X).toReal) (eta L) :=
  integrable_toReal_of_lintegral_ne_top (P.meas_total X).aemeasurable (P.finite X)

lemma total_integral (X) [IsTorsion X] :
    (∫ x, (D.total x X).toReal ∂eta L) = (∫⁻ x, D.total x X ∂eta L).toReal :=
  integral_toReal (P.meas_total X).aemeasurable (ae_lt_top (P.meas_total X) (P.finite X))

lemma real_cap (X) [IsTorsion X] :
    (∫ x, (D.total x X).toReal ∂eta L) ≤ L.H.deg X := by
  rw [P.total_integral]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (P.cap X)).trans_eq
    (ENNReal.toReal_ofReal (L.H.deg_nonneg X))

lemma high [Grid L] (X) [IsTorsion X] {V} (c : Cell V)
    (t r) (h : ∀ x ∈ V, r ≤ D.trace x X t) :
    r * (eta L).real V ≤ ∫ x, (D.total x X).toReal ∂eta L := by
  let f := V.indicator (fun _ => r)
  have i : Integrable f (eta L) :=
    (integrable_indicator_iff c.measurable).mpr (integrableOn_const c.finite.ne)
  have k : ∀ᵐ x ∂eta L, f x ≤ (D.total x X).toReal := by
    filter_upwards [P.ae_finite X] with x hx
    by_cases e : x ∈ V
    · rw [show f x = r from indicator_of_mem e _]
      exact (h x e).trans ((ENNReal.ofReal_le_iff_le_toReal hx).mp (D.trace_le ..))
    · exact (indicator_of_notMem e _).trans_le ENNReal.toReal_nonneg
  have m := integral_mono_ae i (P.integrable X) k
  unfold f at m
  rwa [integral_indicator c.measurable,setIntegral_const,smul_eq_mul,mul_comm] at m

end Budgeted

lemma Solid.real_exact (P : D.Solid) (M N : L.H.C) [IsTorsion M] [IsTorsion N] :
    (∫ x, (D.total x (M ⊗ₒ N)).toReal ∂eta L) = L.H.deg (M ⊗ₒ N) := by
  rw [P.total_integral,P.exactCap,ENNReal.toReal_ofReal (L.H.deg_nonneg _)]

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
