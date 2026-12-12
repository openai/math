module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.VaryingRadii
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.EnergyUltralimits

/-! # Ultralimits of normal speeds; stability of radius derivatives -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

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

variable [IsSurface S] [CompactSpace S] [Finite J] [MeromorphicJets.ImmersionExistence]
  [∀ i, CompleteSpace (X i)] [∀ i, DiskSpace (X i)] [WSpace (UL U o)]
  {a : ∀ i, J → X i} {b : J → UL U o}

section
variable [∀ i, Nonempty (X i)]

theorem boundarySpeed_lim (hw : Agrees U o) (hp : Legal P) (ha : ∀ j, Lim (fun i => a i j) (b j))
    (j : J) {y : ι → Circle} {z} (hy : Tendsto y U (𝓝 z)) :
    Tendsto (fun i => rpm P (a i) j (y i)) U (𝓝 (rpm P b j z)) := by
  have : CompleteSpace (UL U o) := Ultrafilters.complete
  have := Ultrafilters.disk hw
  obtain ⟨h,C,H⟩ := hp.harbor.{v}
  obtain ⟨D,-,d⟩ := diameter_bound b
  apply boundarySpeed_tendsto hp (C*(D+1))
  filter_upwards [Ioc_mem_nhdsGT H.wide] with t ht
  refine ⟨fun i => speedQuotient P (a i) j (y i) t, ?_, ?_⟩
  · have w := H.width j
    have l := filled_lim hw hp ha (fun i => hp.filled (a i)) (hp.filled b)
    exact ((ha j).dist (l.comp ((w.continuous_rim ht.2).subtype_mk (w.read_bay ht.2)) hy)).div_const _
  · exact (eventually_diam ha (fun j k => (d j k).trans_lt (lt_add_one _))).mono fun i h =>
      H.speedQuotient_error (fun j k => (h j k).le) j (y i) ht

theorem boundaryRate_lim (hw : Agrees U o) (hp : Legal P) (ha : ∀ j, Lim (fun i => a i j) (b j))
    (j : J) : Tendsto (fun i => boundaryRate P (a i) j) U (𝓝 (boundaryRate P b j)) := by
  have : CompleteSpace (UL U o) := Ultrafilters.complete
  have := Ultrafilters.disk hw
  exact tendsto_const_nhds.mul (circle
    (fun i => ((hp.filled (a i)).land hp j).speed_continuous.pow 2)
    (((hp.filled b).land hp j).speed_continuous.pow 2)
    (fun _ _ h => (boundarySpeed_lim hw hp ha j h).pow 2))

end

variable [∀ i, PureSpace (X i)]

theorem torque_ul (hw : Agrees U o) (b : J → UL U o) :
    Torque (S := S) b := by
  intro P r x h hr hx
  have hp : Legal P := by simpa using h.widen_mono hr
  let := Fintype.ofFinite J
  have : ∀ i, Nonempty (X i) := fun i => ⟨o i⟩
  have ha := fun j => (b j).lim_rep
  refine le_of_tendsto_of_tendsto' ?_
    ((fee_lim hw (h.widen_mono hx) ha).sub (fee_lim hw hp ha))
    (fun i => torque _ P h hr hx)
  simp_rw [tsum_fintype]
  exact tendsto_finsetSum _ fun j _ => (boundaryRate_lim hw hp ha j).mul_const _

theorem rates (hw : Agrees U o) (hp : Legal P) : Rates P (fee (X := UL U o)) := by
  have : CompleteSpace (UL U o) := Ultrafilters.complete
  have := Ultrafilters.disk hw
  refine ⟨fee_rate hw hp, fun a => ⟨_,hp.filled a⟩, fee_average hw hp,
    fun j b _ hf => (torque_ul hw b).radius hp hf j, ?_⟩
  intro b r s hr hs t
  have : ∀ i, Nonempty (X i) := fun i => ⟨o i⟩
  have ha := fun j => (b j).lim_rep
  have h : (fun j => (1-(t:ℝ)) * r j + t * s j) ≤ 0 := fun j => add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr t.prop.2) (hr j))
    (mul_nonpos_of_nonneg_of_nonpos t.prop.1 (hs j))
  exact le_of_tendsto_of_tendsto' (fee_lim hw (hp.widen_down h) ha)
    (((fee_lim hw (hp.widen_down hr) ha).const_mul _).add
      ((fee_lim hw (hp.widen_down hs) ha).const_mul _))
    (fun i => (hp.rates _).box _ _ _ hr hs t)

end SweepEstimates

theorem SweepEstimates.of_prerequisites.{u,v} [MeromorphicJets.ImmersionExistence] : SweepEstimates.{u,v} :=
  ⟨fun {_} _ {_} _ _ _ _ _ _ => ⟨Ultrafilters.complete, Ultrafilters.lift, Ultrafilters.agree, Ultrafilters.disk,
    fun hw => Ultrafilters.fill_lim hw,
    fun hw => fun hp => fun ha => SweepEstimates.filled_lim hw hp ha,
    fun h => ⟨SweepEstimates.rates h⟩, fun hw => fun hp => SweepEstimates.fee_lim hw hp⟩⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
