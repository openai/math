module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.TotalPeriods
public import OAI.NumberTheory.Transcendence.MumfordTate.M.WalkProbe
public import OAI.NumberTheory.Transcendence.MumfordTate.M.RHAdapt

/-!
# Differential equations of periods

The two chart frames lead to regular singular ODEs even at the point
at infinity.
-/

@[expose] public section
noncomputable section

open TopologicalSpace Topology Filter Polynomial Matrix

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Setup

open Betti Curves

attribute [local irreducible] LogFam.DR Cell.coh Stage.placeD

variable (S : Setup) [StiffGeometry] [Geo.Comparison] [NcfFacts]
variable {c : S.Chart} (c' : S.Lift c) (e : S.Frame c S.indices)
variable {g : ℂ → ℂ} {z : S.base.plane}

abbrev chartPeriods := S.periods (S.restrict c' e)

abbrev affPeriods (e : S.AffFrame) := S.chartPeriods S.first e

/-- Compute a matrix-vector product via the period relation. -/
theorem mulVec {t : ℂ} (ht : S.At c (z : ℂ) t)
    (γ : πpath S.base.anchor z) (v w : S.indices → ℂ)
    (h : (S.atPt (z : ℂ)).PeriodRel (.id _) S.r
      (∑ i, w i • S.placeD (S.on_complex z) ht (e i))
      (S.walk ℂ (.id _) (z : ℂ) rfl γ
        (∑ i, v i • S.hereCoeff ℚ ℂ (S.b i)))) :
    (S.chartPeriods c' e γ).val *ᵥ v = w := by
  let : Cell.Frames.PeriodBC := ⟨fun X s i => X.isBC_period s i⟩
  let r := S.complexFrame (S.restrict c' e) γ
  apply r.bijective_D.injective
  change r.D (r.period.val *ᵥ v) = r.D w
  rw [Cell.Frames.D_period, Cell.Frames.B_apply, Cell.Frames.D_apply]
  rw [← Cell.period_eq_iff, map_sum, map_sum] at h
  simp only [map_smul] at h
  simp only [Cell.Frames.dc, r, complexFrame, S.restrict_d c' e _ ht, S.atFrame_bc]
  exact h.symm

variable [LogFam.DiskTheorem]

/-- Locally a column of the period matrix is a holomorphic solution,
by following its Betti vector around a disk and interpreting it
as a class on the probe. -/
theorem column (hg : S.Param c g)
    (γ : πpath S.base.anchor z) {t : ℂ} (ht : g t = (z : ℂ)) (j : S.indices) :
    ∃ (U : Opens ℂ) (_ : t ∈ U) (f : S.indices → HolFunc U),
      (∀ (w : U) i, ((S.chartPeriods c' e).near γ (g w)).val i j = f i w) ∧
      (∀ (w : U) i,
        RH.evQ w c.d * HolFunc.derivative (f i) w +
        ∑ k, RH.evQ w (S.matrix e i k) * f k w = 0) := by
  obtain ⟨V, hV, q, hq, b, hb⟩ :=
    hg.walk_local ℂ ht γ (S.hereCoeff ℚ ℂ (S.b j))
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (V.isOpen.mem_nhds hV)
  let U : Opens ℂ := ⟨Metric.ball t δ, Metric.isOpen_ball⟩
  let k : C(U, V) := ContinuousMap.inclusion hsub
  obtain ⟨f, hf⟩ := S.disk U ⟨_,_,hδ,rfl⟩ e
    ((S.atChart c).resB ℂ S.r (qProbe U) (qProbe V) k (fun _ => rfl) b)
  refine ⟨U, Metric.mem_ball_self hδ, f, fun w i => ?_, hf.ode⟩
  rw [Periods.near, show toU S.base.poles (g w) = q (k w) from hq.toU (k w)]
  have hw := hf.period w (S.on_complex (q (k w))) (hq (k w)).2
  erw [Cell.evB_resB] at hw
  have he := S.mulVec c' e (hq (k w)).2
    (γ.trans (direct z (q (k w)))) (Pi.single j 1) (fun i => f i w) (by
      simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      rw [← hb]
      exact hw)
  simpa using congrFun he i

open RH

theorem solutionOn (hg : S.Param c g) :
    SolutionOn g c.d (S.matrix e) (S.chartPeriods c' e).along := by
  intro r t h
  apply matrix_hasDerivAt.mpr
  intro i j
  obtain ⟨U, ht, f, hp, ho⟩ := S.column c' e hg r.path h.symm j
  let v : U := ⟨t, ht⟩
  have nz : evQ t c.d ≠ 0 :=
    ((hg.pos (t := t) (by rw [← h]; exact r.x.prop)).isUnit
      (by rw [← h]; exact S.on_complex _)).ne_zero
  have e0 (k) : ((S.chartPeriods c' e).along r).val k j = f k v := by
    have := hp v k
    rw [show g v = _ from h.symm, Periods.near_self] at this
    exact this
  have eq : (-(conn c.d (S.matrix e) t * ((S.chartPeriods c' e).along r).val)) i j =
      HolFunc.derivative (f i) v := by
    rw [conn, Matrix.smul_mul, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, ← mul_neg,
      inv_mul_eq_iff_eq_mul₀ nz, Matrix.mul_apply]
    simp_rw [e0]
    exact (eq_neg_of_add_eq_zero_left (ho v i)).symm
  rw [eq]
  apply ((f i).hasDerivAt v).congr_of_eventuallyEq
  filter_upwards [U.isOpen.mem_nhds ht] with w hw
  exact (hp ⟨w,hw⟩ i).trans ((f i).fn_coe _).symm

theorem regInfinity (e : S.TotalFrame) : RegInfinity (S.periods e).along := by
  obtain ⟨b⟩ := S.exists_frame S.second
  let e' := S.restrict S.second b
  refine ⟨_, _, _, glBetween S.R e' e, S.C.inv.sep, ?_,
    S.solutionOn S.second b S.param_inv, fun r => ?_⟩
  · change S.C.inv.d.eval₂ _ _ = _
    rw [eval₂_at_zero, S.C.inv.coeff_zero, map_zero]
  · exact Units.ext (S.periods_transform e' e (e'.formsBasis.expresses e.formsBasis) _)

theorem solution (e : S.AffFrame) :
    Solution (S.matrix e) (S.affPeriods e).along :=
  fun r => S.solutionOn S.first e S.param_aff r _ rfl

omit [LogFam.DiskTheorem] [Geo.Comparison] [StiffGeometry] in
lemma canonical (e : S.AffFrame) :
    Canonical S.base (S.matrix e) :=
  fun z hz => S.residue e z ((pole_iff _).mp hz)

theorem analytic (e : S.AffFrame) :
    (S.affPeriods e).IsAnalytic := by
  intro z γ i j
  obtain ⟨U, hz, f, hp, -⟩ := S.column S.first e S.param_aff γ rfl j
  refine ((f i).analyticAt ⟨_,hz⟩).congr ?_
  filter_upwards [U.isOpen.mem_nhds hz] with w hw
  exact ((f i).fn_coe _).trans (hp ⟨w,hw⟩ i).symm

theorem isPeriod (h : S.Prepared) (e : S.AffFrame) :
    S.P.IsPeriod (S.affPeriods e) :=
  ⟨S.analytic e, fun p _ γ => S.periods_mon _ h p γ⟩

omit [StiffGeometry] [Geo.Comparison] [NcfFacts] [LogFam.DiskTheorem] in
private lemma periods_ext {A B : S.ComparisonData}
    (h : ∀ {z : S.base.plane} (γ : πpath S.base.anchor z), A γ = B γ) : A = B := by
  cases A; cases B
  congr
  funext _ γ
  exact h γ

omit [LogFam.DiskTheorem] in
lemma gauge (e : S.AffFrame) (G : GL S.indices ℚ[X]) :
    ∃ e' : S.AffFrame, S.affPeriods e' = (S.affPeriods e).gauge G := by
  obtain ⟨e',h⟩ : ∃ e' : S.AffFrame, Expresses G.val e e' := by
    have ex : Expresses (G⁻¹).val (fun j => ∑ i, (G⁻¹).val i j • e i) e :=
      ⟨fun _ => rfl⟩
    obtain ⟨b,hb⟩ := ex.formsBasis e.formsBasis
    exact ⟨b, by rw [hb]; simpa only [inv_inv] using ex.inv⟩
  have h' : Expresses (G.val.map S.first.map) (S.restrict S.first e) (S.restrict S.first e') :=
    (h.mapₛₗ (S.rat S.first)).congr (fun _ => (S.restrict_apply ..).symm)
      (fun _ => (S.restrict_apply ..).symm)
  refine ⟨e', S.periods_ext fun {z} γ => Units.ext ?_⟩
  rw [affPeriods, chartPeriods, S.periods_transform _ _ h']
  have hm := (S.at_aff (z : ℂ)).map_eq S.first (S.on_complex z)
  rw [show (G.val.map S.first.map).map (S.ev (z : ℂ) (S.on_complex z)) = G.val.map (evQ z) from
      Matrix.ext fun i j => DFunLike.congr_fun hm (G.val i j)]
  rfl

theorem adapted (h : S.Prepared)
    {τ : ℂ} (hτ : τ ≠ 0)
    (hj : ∀ (e : S.AffFrame) σ, ∃ t, IsGood (jump (S.affPeriods e).along σ).val
        S.P.bC.val S.P.bC.val (τ⁻¹ * σ τ) t) :
    ∃ e : S.AffFrame, Nonempty (S.P.Adapted (S.affPeriods e) τ) := by
  obtain ⟨e⟩ := S.exists_frame S.first
  obtain ⟨G,hG⟩ := Probe.exists_adapted h.valid (S.isPeriod h e)
    (S.solution e) (S.regInfinity _) (S.canonical e) hτ (hj e)
  obtain ⟨e',he'⟩ := S.gauge e G
  exact ⟨e', he'.symm ▸ hG⟩

end OAI.NumberTheory.Transcendence.MumfordTate.M.Setup
