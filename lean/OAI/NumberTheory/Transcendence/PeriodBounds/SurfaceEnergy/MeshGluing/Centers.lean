module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.InteriorNet
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.MeshTracking
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.Penalty

/-!
# Constructing centers

The simple scale change in this file is akin to FieldRecovery.Lens.weaken.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
open SurfaceMetric MetricMesh OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal

open FieldRecovery

/-! ### Centered stencils -/

section

variable {ι S : Type} [MetricSpace S] [ChartedSpace ℂ S]

theorem here_one (A : ℝ) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) (rd : Round S A h) :
    Round S (A/h) 1 := by
  intro x
  obtain ⟨t,r,e,l⟩ := rd x
  have ap : 0 < A := zero_lt_one.trans_le l.one_le
  have ae : A ≤ A/h := (le_div_iff₀ hh).mpr (mul_le_of_le_one_right ap.le hh')
  have m := l.weaken ae
  refine ⟨t,r,e,m.one_le,one_pos,l.scale,l.source,fun s hs hs' => ?_,fun s hs hs' => ?_⟩
  · refine (closedBall_subset_closedBall ?_).trans (l.inner s hs hs')
    rw [mul_one, div_div_eq_mul_div]
    gcongr ?_ * _ / _
    exact rpow_down hs.le hs' ap.le ae
  · refine (m.outer s hs hs').trans (closedBall_subset_closedBall ?_)
    gcongr

variable {M : Mesh ι} {p : ι → ℂ → S}

/-- Auto profile from stippling estimates at scale one, centered. -/
theorem pointillist (m : dist = tread p 1) (hp : M.Presents p)
    {A c : ℝ} {P : ι → Port S} (st : BufferedNet A 1 c P)
    (cent : ∀ i, (P i).center = p i core)
    (small : A * c ^ (1/A) ≤ 1/8) (i : ι) :
    ∃ r, Sits (Real.log 16) r (p i) (P i) ∧ Tiny A c r := by
  let D := closedBall core (A * c ^ (1/A)) ∩ interior patch
  have into : ((P i).add (Real.log 16)).disk ⊆ p i '' D := by
    refine (st.outer i).trans ?_
    rw [cent, mul_one]
    simpa only [one_mul] using (Pace.unit m).corner hp i small
  obtain ⟨r,hr⟩ := sits_of_here (st.legal.sound i)
    (into.trans (image_mono inter_subset_right))
  have rc : r 0 = core :=
    (hp.eq_of_mem_interior core_mem_interior hr.zero ((cent i).symm.trans hr.center)).2.symm
  refine ⟨r,hr,rc,?_,?_⟩
  · have cp := st.rel.1
    have ap := zero_lt_one.trans_le st.one_le
    apply hr.pudgy_of_inner hp widening_pos.le (by positivity)
    intro z hz hz'
    apply st.inner
    rw [cent, mem_closedBall, m, mul_one, ←rc]
    exact (tread_step _ _ _ hz' hr.zero).trans hz
  · rw [hr.collar] at into
    intro z hz
    obtain ⟨w,hw,ew⟩ := into (mem_image_of_mem _ hz)
    exact (hp.injOn i hw.2 (hr.patch_subset hz) ew) ▸ hw.1

end

theorem shrinking {A : ℝ} (hA : 0 < A) :
    Tendsto (fun c : ℝ => A * c ^ (1/A)) (𝓝[>] 0) (𝓝 0) := by
  have hp : 0 < 1/A := by positivity
  have g : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa only [id_eq, Real.zero_rpow hp.ne', mul_zero] using
    (g.rpow_const (Or.inr hp.le)).const_mul A

theorem CenterData.of_prerequisites [Geometry] : CenterData where
  hosts n := by
    intro K hK
    obtain ⟨A,hA,h⟩ := Geometry.room n hK
    obtain ⟨h,rd,h0,h1⟩ := (h.and (show ∀ᶠ h in fine, 0 < h ∧ h ≤ 1/8 from
      Ioc_mem_nhdsGT (by positivity))).exists
    let B := A/h
    have hB : 8 ≤ B := (le_div_iff₀ h0).mpr (by linarith)
    have bp : 0 < B := (by norm_num : (0:ℝ) < 8).trans_le hB
    refine ⟨B,loose B,hB,hB.trans (loose_ge B),?_⟩
    filter_upwards [petite_eventually bp, Ioc_mem_nhdsGT
      (show 0 < 1/(16*B) by positivity),
      (shrinking (bp.trans_le (loose_ge B))).eventually
        (ge_mem_nhds (by positivity : (0:ℝ) < 1/8))]
      with c sm hc small
    intro ι _ S _ _ _ M g p hp hn hg m
    have room : Round S B 1 :=
      here_one A h0 (by linarith) (rd hp hn hg m)
    choose t r e l using fun i => room (p i core)
    have sep := (Pace.unit m).sep hp.toPresents hB
    have cov := (Pace.unit m).cov hp.toPresents hB
    let P i := bud (t i) (r i) c
    have et : Etch B 1 c P :=
      engrave (by linarith) one_pos sm t r l (by simpa only [e]) (by simpa only [e])
    have st := stipple_of_either ((le_div_iff₀' (by positivity)).mp hc.2) (Or.inl et)
    choose q sq tq using pointillist m hp.toPresents st e small
    exact ⟨P,q,et,st,sq,tq⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
