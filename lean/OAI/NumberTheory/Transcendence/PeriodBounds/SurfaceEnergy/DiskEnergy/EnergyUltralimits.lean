module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.EquicontinuousLimits
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.EnergyDerivative

/-!
# Fees under ultralimits

Pass the frozen inequality: all tests at fixed-depth and fixed displacements.
For scalar integrals, follow CAT.UL.W.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open OAI.Analysis.Harmonic
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

namespace SweepEstimates
open UL

universe u v
variable {ι : Type u} {U : Ultrafilter ι} {X : ι → Type v}
  [∀ i, MetricSpace (X i)] [∀ i, WSpace (X i)] [∀ i, Space (X i)]
  {o : ∀ i, X i} {J : Type} {P : J → Port S}

theorem circle {f : ι → Circle → ℝ} {g : Circle → ℝ} (hf : ∀ i, Continuous (f i))
    (hg : Continuous g) (h : ∀ y x, Tendsto y U (𝓝 x) →
      Tendsto (fun i => f i (y i)) U (𝓝 (g x))) :
    Tendsto (fun i => ∫ z, f i z ∂OAI.Analysis.Harmonic.circleMeasure) U (𝓝 (∫ z, g z ∂OAI.Analysis.Harmonic.circleMeasure)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have b : ∀ᶠ i in (U : Filter ι), ∀ z, ‖f i z - g z‖ ≤ ε/2 :=
    compact_test fun y x hy =>
      (((h y x hy).sub ((hg.tendsto x).comp hy)).norm).eventually_le_const (by simp [he])
  filter_upwards [b] with i hb
  rw [dist_eq_norm_sub, ← integral_sub (loop_integrable (hf i)) (loop_integrable hg)]
  exact (norm_integral_le_of_norm_le_const (.of_forall hb)).trans_lt (by simpa)

def cash (P : J → Port S) (b : J → UL U o) :=
  limUnder (U : Filter ι) fun i => fee P (fun j => (b j).rep i)

variable [IsSurface S] [CompactSpace S] [Finite J]

omit [∀ i, WSpace (X i)] [∀ i, Space (X i)] in
theorem eventually_diam {a : ∀ i, J → X i} {b : J → UL U o}
    (ha : ∀ j, Lim (fun i => a i j) (b j)) {D : ℝ}
    (h : ∀ j k, dist (b j) (b k) < D) :
    ∀ᶠ i in (U : Filter ι), ∀ j k, dist (a i j) (a i k) < D :=
  eventually_all.mpr fun j => eventually_all.mpr fun k =>
    ((ha j).dist (ha k)).eventually_lt_const (h j k)

omit [∀ i, WSpace (X i)] [∀ i, Space (X i)] in
theorem mass {a c : ∀ i, J → X i} {b d : J → UL U o}
    (ha : ∀ j, Lim (fun i => a i j) (b j))
    (hc : ∀ j, Lim (fun i => c i j) (d j)) :
    Tendsto (fun i => ∑' j, dist (a i j) (c i j)) U (𝓝 (∑' j, dist (b j) (d j))) := by
  let := Fintype.ofFinite J
  simp_rw [tsum_fintype]
  exact tendsto_finsetSum _ fun j _ => (ha j).dist (hc j)

variable [MeromorphicJets.ImmersionExistence]
  [∀ i, CompleteSpace (X i)] [∀ i, DiskSpace (X i)] [∀ i, PureSpace (X i)]
  {a : ∀ i, J → X i} {b : J → UL U o}

theorem fee_exists (hp : Legal P) (ha : ∀ j, Lim (fun i => a i j) (b j)) :
    ∃ r : ℝ, Tendsto (fun i => fee P (a i)) U (𝓝 r) := by
  have : ∀ i, Nonempty (X i) := fun i => ⟨o i⟩
  obtain ⟨w,C,H⟩ := hp.harbor.{v}
  obtain ⟨D, -, h⟩ := diameter_bound b
  have bnd := (mass ha (fun _ => lim_base)).const_mul (2 * Real.pi * (D+1) / w)
  obtain ⟨r,hr⟩ := bnd.isBoundedUnder_le
  have e : ∀ᶠ i in (U : Filter ι), fee P (a i) ∈ Icc 0 r := by
    filter_upwards [eventually_diam ha (fun j k => (h j k).trans_lt (lt_add_one D)),
      eventually_map.mp hr] with i hi he
    have R := hp.rates (X i)
    refine ⟨R.nonneg _, le_trans ?_ he⟩
    simpa [R.const] using R.diff hp H.width (fun j k => (hi j k).le) (fun _ => o i)
  exact (isCompact_Icc.ultrafilter_le_nhds' (U.map fun i => fee P (a i)) e).imp fun _ h => h.2

theorem diff (hp : Legal P) {c : ∀ i, J → X i} {d : J → UL U o}
    (ha : ∀ j, Lim (fun i => a i j) (b j))
    (hc : ∀ j, Lim (fun i => c i j) (d j)) {r s D w : ℝ}
    (hr : Tendsto (fun i => fee P (a i)) U (𝓝 r))
    (hs : Tendsto (fun i => fee P (c i)) U (𝓝 s))
    (hw : ∀ j, Width P j w)
    (hb : ∀ j k, dist (b j) (b k) < D) (hd : ∀ j k, dist (d j) (d k) < D) :
    |r - s| ≤ (2 * Real.pi * D / w) * ∑' j, dist (b j) (d j) := by
  have : ∀ i, Nonempty (X i) := fun i => ⟨o i⟩
  refine le_of_tendsto_of_tendsto (hr.sub hs).abs ((mass ha hc).const_mul _) ?_
  filter_upwards [eventually_diam ha hb, eventually_diam hc hd] with i hb hd
  exact (hp.rates _).lip hp hw (fun j k => (hb j k).le) (fun j k => (hd j k).le)

theorem limitEnergy_lim (hp : Legal P) (ha : ∀ j, Lim (fun i => a i j) (b j)) :
    Tendsto (fun i => fee P (a i)) U (𝓝 (cash P b)) := by
  obtain ⟨w,C,H⟩ := hp.harbor.{v}
  obtain ⟨D,-,d⟩ := diameter_bound b
  have d' := fun j k => (d j k).trans_lt (lt_add_one _)
  obtain ⟨r,hr⟩ := fee_exists hp ha
  have hb := fun j => (b j).lim_rep
  have de := diff hp ha hb hr (tendsto_nhds_limUnder (fee_exists hp hb)) H.width d' d'
  have eq : r = cash P b := sub_eq_zero.mp (by simpa [cash] using de)
  rwa [← eq]

-- Like Rates.continuous
theorem limitEnergy_cont (hp : Legal P) : Continuous (cash P (U := U) (o := o)) := by
  obtain ⟨w, hw, hw'⟩ := hp.buffer
  refine continuous_iff_continuousAt.mpr fun a => ?_
  obtain ⟨d,-,ha⟩ := diameter_bound a
  have hb : ∀ᶠ b in 𝓝 a, ∀ i j, dist (b i) (b j) < d + 1 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (((continuous_apply i).dist (continuous_apply j)).tendsto a).eventually
        (gt_mem_nhds ((ha i j).trans_lt (lt_add_one _)))
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp_rw [Real.dist_eq]
  refine squeeze_zero' (.of_forall fun _ => abs_nonneg _)
    (hb.mono fun b k => diff hp (fun i => (b i).lim_rep) (fun i => (a i).lim_rep)
      (limitEnergy_lim hp fun i => (b i).lim_rep) (limitEnergy_lim hp fun i => (a i).lim_rep)
      (hw'.width hw) k hb.self_of_nhds) ?_
  have ha' : Continuous (fun b : J → UL U o => (2 * Real.pi * (d+1) / w) * ∑' i, dist (b i) (a i)) := by
    let := Fintype.ofFinite J
    simp_rw [tsum_fintype]
    fun_prop
  simpa using ha'.tendsto a

variable [WSpace (UL U o)]

omit [∀ i, PureSpace (X i)] in
theorem collarPotential_lim (hw : Agrees U o) (hp : Legal P) {t : ℝ} (ht : ∀ j, Width P j t)
    (ha : ∀ j, Lim (fun i => a i j) (b j))
    {f : ∀ i, S → X i} {g : S → UL U o} (hf : ∀ i, Filled P (a i) (f i)) (hg : Filled P b g)
    {c : ∀ i, J → X i} {d : J → UL U o} (hc : ∀ j, Lim (fun i => c i j) (d j)) :
    Tendsto (fun i => collarPotential P (f i) t (c i)) U (𝓝 (collarPotential P g t d)) := by
  let := Fintype.ofFinite J
  simp_rw [collarPotential, tsum_fintype]
  refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun j _ => ?_)
  have ct := (ht j).continuous_rim le_rfl
  exact circle
    (fun i => (((continuous_const.dist ((hf i).continuous.comp ct)).pow 2).div_const t))
    (((continuous_const.dist (hg.continuous.comp ct)).pow 2).div_const t)
    (fun _ z hz => (((hc j).dist
      ((filled_lim hw hp ha hf hg).comp (ct.subtype_mk ((ht j).read_bay le_rfl)) hz)).pow 2).div_const _)

theorem limitEnergy_fixedVariation (hw : Agrees U o) {w C} (H : Harbor.{v} P w C) :
    Frozen P (cash P (U := U) (o := o)) w C := by
  intro a b D V da db dab g hg t ht
  have : ∀ i, Nonempty (X i) := fun i => ⟨o i⟩
  have ha := fun j => (a j).lim_rep
  have hb := fun j => (b j).lim_rep
  have hf := fun i => H.legal.filled (fun j => (a j).rep i)
  have wt := fun j => (H.width j).mono ht.1 ht.2
  refine le_of_tendsto_of_tendsto
    ((((limitEnergy_lim H.legal hb).sub (limitEnergy_lim H.legal ha)).sub
      ((collarPotential_lim hw H.legal wt ha hf hg hb).sub
        (collarPotential_lim hw H.legal wt ha hf hg ha))).abs) ((mass ha hb).const_mul _) ?_
  have d : ∀ᶠ i in (U : Filter ι), ∀ j, dist ((a j).rep i) ((b j).rep i) < V :=
    eventually_all.mpr fun j => ((ha j).dist (hb j)).eventually_lt_const (dab j)
  filter_upwards [eventually_diam ha da, eventually_diam hb db, d] with i da db dab
  exact (H.legal.rates (X i)).variationalEstimate.frozen H _ _ D V da db dab _ (hf i) t ht

theorem limitEnergy_rate (hw : Agrees U o) (hp : Legal P) : Rate P (cash P (U := U) (o := o)) where
  const x := by
    have : ∀ i, Nonempty (X i) := fun i => ⟨o i⟩
    exact tendsto_nhds_unique (limitEnergy_lim hp (fun _ => x.lim_rep))
      (tendsto_const_nhds.congr fun i => ((hp.rates _).const _).symm)
  value _ y {_} hf := by
    obtain ⟨_,_,H⟩ := hp.harbor.{v}
    let : CompleteSpace (UL U o) := Ultrafilters.complete
    have := Ultrafilters.disk hw
    exact (limitEnergy_fixedVariation hw H).derivative hp H.wide hf y

theorem cash_eq (hw : Agrees U o) (hp : Legal P) :
    cash P (U := U) (o := o) = fee P :=
  haveI : CompleteSpace (UL U o) := Ultrafilters.complete
  haveI := Ultrafilters.disk hw
  (limitEnergy_rate hw hp).eq_fee fun a => ⟨_, hp.filled a⟩

theorem fee_rate (hw : Agrees U o) (hp : Legal P) : Rate P (fee P (X := UL U o)) :=
  cash_eq hw hp ▸ limitEnergy_rate hw hp

theorem fee_lim (hw : Agrees U o) (hp : Legal P) (ha : ∀ j, Lim (fun i => a i j) (b j)) :
    Tendsto (fun i => fee P (a i)) U (𝓝 (fee P b)) := by
  rw [← cash_eq hw hp]
  exact limitEnergy_lim hp ha

theorem fee_average (hw : Agrees U o) (hp : Legal P) : OnLoops (fee P (X := UL U o)) := by
  have : ∀ i, Nonempty (X i) := fun i => ⟨o i⟩
  have hc := cash_eq hw hp ▸ limitEnergy_cont hp (U := U) (o := o)
  intro a
  choose f hf using fun j => Ultrafilters.lift (a j)
  refine le_of_tendsto_of_tendsto' (fee_lim hw hp fun j => hw (hf j)) ?_
    (fun i => (hp.rates _).average (fun j => f j i))
  exact circle
    (fun i => ((hp.rates _).continuous hp).comp (continuous_pi fun j => (f j i).continuous))
    (hc.comp (continuous_pi fun j => (a j).continuous))
    (fun _ _ h => fee_lim hw hp fun j => hf j h)

end SweepEstimates
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
