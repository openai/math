module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.MeasurementLaws

/-!
# Barycenter rules

See also D.Averages (analogous formulas including applying
`prod_bary` to a pair isometry) and StateSpace.Beta.SunProof (LSC+bound).
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec
open Filter MeasureTheory OAI.NumberTheory.Transcendence.Schanuel CAT SurfaceEnergy

section

variable {X : Type*} [MetricSpace X] {s : Set X} {g : X → ℝ} {Ω : Type*}
  [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → X}

private lemma measurable_cost (hs : IsClosed s) (hg : LowerSemicontinuousOn g s)
    (hf : AEStronglyMeasurable f μ) (h : ∀ᵐ w ∂μ, f w ∈ s) : AEMeasurable (g ∘ f) μ := by
  borelize X
  have e := MeasurableEmbedding.subtype_coe hs.measurableSet
  refine ((e.measurable_extend (lowerSemicontinuous_restrict_iff.mpr hg).measurable
    (measurable_const (a := (0 : ℝ)))).comp_aemeasurable hf.aemeasurable).congr ?_
  exact h.mono fun w hw => e.injective.extend_apply _ _ (⟨f w, hw⟩ : s)

end

section Nodes

variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry] {t : Therm}

local notation "N" => ComplexState A t Unit
local notation "Z" => WithLp 2 (ComplexState A t Unit × ComplexState A t Unit)

section

variable [Laws] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma iso : Isometry (fun z : Z => pair z.fst z.snd) :=
  .of_dist_eq fun _ _ => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    ((Laws.domains.dist_pair ..).trans (prod_dist_sq ..).symm)

private lemma factor {a b : Ω → N} (ha : IsL1 μ a) (hb : IsL1 μ b) :
    IsL1 μ (fun w => pair (a w) (b w)) ∧
    bary μ (fun w => pair (a w) (b w)) = pair (bary μ a) (bary μ b) := by
  have e := (ha.prod hb).isometry_bary iso
  rw [ha.prod_bary hb] at e
  exact ⟨(ha.prod hb).map iso.lipschitzWith, e.symm⟩

private lemma components {a b : Ω → N} (h : IsL1 μ (fun w => pair (a w) (b w))) :
    IsL1 μ a ∧ IsL1 μ b := by
  have j : IsL1 μ (fun w => WithLp.toLp 2 (a w, b w)) := by
    refine ⟨iso.isEmbedding.aestronglyMeasurable_comp_iff.mp h.meas, fun x => ?_⟩
    simp_rw [← iso.dist_eq _ x]
    exact h.int _
  have q := j.map (WithLp.prod_lipschitzWith_ofLp _ _ _)
  exact ⟨q.map LipschitzWith.prod_fst, q.map LipschitzWith.prod_snd⟩

private lemma jensen [Meter] {a b : Ω → N} (ha : IsL1 μ a) (hb : IsL1 μ b)
    {P : PairGauge} (p : Matches P) {C : ℝ}
    (h : ∀ᵐ w ∂μ, UnitaryPairBound (a w) (b w) C) :
    UnitaryPairBound (bary μ a) (bary μ b) C ∧
      Integrable (fun w => P.H (a w) (b w)) μ ∧
      P.H (bary μ a) (bary μ b) ≤ ∫ w, P.H (a w) (b w) ∂μ := by
  have ls := Laws.atA (A := A) (t := t) p
  have closed := Laws.domains.closed (A := A) (t := t) C
  have arc {x y : N} (h : UnitaryPairBound x y C) : Arc x y := ⟨h.1,h.2.1,_,h.2.2⟩
  have i : Integrable (fun w => P.H (a w) (b w)) μ := by
    refine Integrable.of_bound (measurable_cost closed (ls.lsc C)
      (ha.meas.prodMk hb.meas) h).aestronglyMeasurable (8 * C^2) ?_
    filter_upwards [h] with w hw
    rw [Real.norm_of_nonneg ((Meter.atA p).nonneg (arc hw))]
    exact ls.H_le hw
  have epi := (lowerSemicontinuousOn_iff_isClosed_epigraph closed).mp (ls.lsc C)
  have e := (ha.prod hb).jensen i (fun z : Z => fun r => UnitaryPairBound z.fst z.snd C ∧ P.H z.fst z.snd ≤ r)
    (epi.preimage (((WithLp.homeomorphProd 2 _ _).continuous.comp continuous_fst).prodMk
      continuous_snd))
    (by
      rintro _ _ _ _ ⟨hx,g⟩ ⟨hy,g'⟩ s
      rw [prod_chord]
      exact ⟨Laws.domains.hcap_chord hx hy s,
        (ls.convex_H (arc hx) (arc hy) s).trans (add_le_add
          (mul_le_mul_of_nonneg_left g (unitInterval.one_minus_nonneg s))
          (mul_le_mul_of_nonneg_left g' (unitInterval.nonneg s)))⟩)
    (h.mono fun _ hw => ⟨hw,le_rfl⟩)
  rw [ha.prod_bary hb] at e
  exact ⟨e.1,i,e.2⟩

end

end Nodes

theorem Average.of_prerequisites [Laws] [Meter] : Average where
  atA p := {
    factor := factor
    components := components
    disp := by
      intro _ _ _ _ _ _ ha hb g hg C h
      dsimp only
      rw [← (factor ha hb).2]
      exact (factor ha hb).1.bary_mem (Laws.domains.disp_closed g hg C)
        (fun _ hx _ hy => Laws.domains.disp_chord g hg hx hy) h
    orbit := by
      intro _ _ _ _ _ _ ha hb C h
      rw [← (factor ha hb).2]
      exact (factor ha hb).1.bary_mem (Laws.domains.orbit_closed C)
        (fun _ hx _ hy => Laws.domains.orbit_chord hx hy) h
    jensen := fun ha hb => jensen ha hb p
  }

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
