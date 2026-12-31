module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Playing

/-! Nearby good readings: a cheap gauge does not leave much tail at some
evaluation in any prescribed open set. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

namespace Venue
open Filter
open scoped Topology
variable {D : Venue L} {V : Set L.Pt}

lemma integral_trace_le [TotalOnKit B.R]
    (X : L.H.C) [IsTorsion X] (v : B.R.Place) (t : ℝ) :
    (∫ e, e.trace ((realizer L).c X) t ∂v.rawLaw) ≤ L.H.deg X := by
  have r := fare_realizer L
  have : IsTorsion ((realizer L).c X) := B.R.rk_eq_zero.mp ((r.rk _).trans (IsTorsion.rk_eq _))
  exact (v.integral_raw_le _ t).trans_eq ((r.deg X).trans (one_mul _))

lemma Playing.good [Grid L] [TotalOnKit B.R] [Wind L] [SlopeTensor B.R]
    (P : D.Playing) (c : Cell V)
    {e : (D.spot V).Eval} {A : (D.spot V).Eval → Prop}
    (a : ∀ᶠ y in 𝓝 e, A y)
    {s t u : ℝ} (hs : 0 < s) (ht : s ≤ t) (hu : s < u) :
    ∃ f : Gauge L.H, Imprints D.spot V s f ∧
      ∃ y, A y ∧ D.inlet V y ∈ V ∧
        y.trace ((realizer L).c f.U.quot) t < f.B.rank * u := by
  let v := D.spot V
  obtain ⟨S,hS,o,he⟩ := mem_nhds_iff.mp a
  let T' := S ∩ D.inlet V ⁻¹' V
  have m : MeasurableSet T' := (o.inter (c.isOpen.preimage (P.cont c))).measurableSet
  have p : 0 < v.rawLaw.real T' := by
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    have eq : S =ᵐ[ v.rawLaw ] T' := by
      filter_upwards [P.inlet_ae c] with y hy
      exact propext (and_iff_left hy).symm
    rw [← measure_congr eq]
    exact (o.measure_pos _ ⟨e,he⟩).ne'
  obtain ⟨ε,pos,k⟩ := exists_between (mul_pos (sub_pos.mpr hu) p)
  obtain ⟨f,b,d⟩ := P.cheap c _ _ hs pos
  refine ⟨f,d,?_⟩
  by_contra! h
  let F (y : v.Eval) := y.trace ((realizer L).c f.U.quot) t
  have nn (y) : 0 ≤ F y - f.B.rank * s :=
    sub_nonneg.mpr ((d.deep c Subset.rfl y).trans (y.trace_mono _ ht))
  have i : Integrable F v.rawLaw :=
    (Place.Eval.continuous_trace ..).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have j : Integrable (fun y => F y - f.B.rank * s) v.rawLaw := i.sub (integrable_const _)
  have lo (y) (hy : y ∈ T') : f.B.rank * u - f.B.rank * s ≤ F y - f.B.rank * s :=
    sub_le_sub_right (h _ (hS hy.1) hy.2) _
  have bound := (setIntegral_ge_of_const_le_real m (measure_ne_top _ _) lo
    j.integrableOn).trans (setIntegral_le_integral j (.of_forall nn))
  rw [integral_sub i (integrable_const _), integral_const, v.real_rawLaw,
    smul_eq_mul] at bound
  have budget : (∫ y, F y ∂v.rawLaw) ≤ (s * v.weight + ε) * f.B.rank :=
    (integral_trace_le f.U.quot v t).trans ((div_le_iff₀ f.pos).mp b)
  linarith only [bound,budget,mul_lt_mul_of_pos_left k f.pos]
end Venue
end OAI.NumberTheory.Langlands.FundamentalCurve.Strand
