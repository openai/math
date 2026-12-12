module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.FiniteArea
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetric
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.UnramifiedCovers
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.ThinPart
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SurfaceCap
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Axes
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CuspPlots
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CuspParameter

/-!
# Capping the finite-area surface

From fans (horodisk coordinates from short movers),
obtain explicit punctured-disk coordinates modeling each end.
These provide input for capping via ThermalShift.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Metric Set Topology Filter MeasureTheory
open scoped MatrixGroups Real

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]

namespace CuspAreaBounds

/-! ### Ends

Tails of escaping tile germs are equal or disjoint.
Idea related e.g. to limit arguments for cusps
(MCurve.Disks), capping (ThermalShift), and trapping disks
via compact boundaries (KeelWall).
-/

open CoverCompactification

private structure Reach (f : Filter S) : Prop where
  out : f ≤ cocompact S
  tiled : ∃ c : Tile S, c.source ∈ 𝓝[≠] 0 ∧ tail c = f

variable {f g : Filter S}

omit [IsSurface S] in
private lemma Reach.conn (h : Reach f) {u} (hu : u ∈ f) :
    ∃ v ∈ f, IsPreconnected v ∧ v ⊆ u := by
  obtain ⟨c,m,rfl⟩ := h.tiled
  obtain ⟨t,t0,b⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (inter_mem m (mem_map.mp hu))
  obtain ⟨s,s0,st,-,p⟩ := FiniteSurfaceMaps.disk t0 (A := {0}ᶜ) (by simp)
  have a := (inter_subset_inter_left _ st).trans b
  refine ⟨_, image_mem_map (inter_mem (mem_nhdsWithin_of_mem_nhds s0) self_mem_nhdsWithin),
    p.isConnected.isPreconnected.image _ (c.continuousOn.mono (a.trans inter_subset_left)),
    image_subset_iff.mpr (a.trans inter_subset_right)⟩

private lemma sealed (c : Tile S) (h : tail c ≤ cocompact S) {s}
    (k : IsCompact s) (m : s \ {0} ⊆ c.source) :
    IsClosed (c '' (s \ {0})) := by
  have := ChartedSpace.locallyCompactSpace ℂ S
  refine isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨K,kK,xK⟩ := exists_compact_mem_nhds x
  obtain ⟨r,rp,b⟩ := nhdsWithin_basis_ball.mem_iff.mp (mem_map.mp (h kK.compl_mem_cocompact))
  have sub : s \ ball 0 r ⊆ s \ {0} :=
    sdiff_subset_sdiff_right (singleton_subset_iff.mpr (mem_ball_self rp))
  refine image_mono sub (((k.inter_right isOpen_ball.isClosed_compl).image_of_continuousOn
    (c.continuousOn.mono (sub.trans m))).isClosed.mem_of_frequently_of_tendsto ?_ tendsto_id)
  refine ((mem_closure_iff_frequently.mp hx).and_eventually
    (eventually_mem_set.mpr xK)).mono ?_
  rintro _ ⟨⟨z,⟨zs,n⟩,rfl⟩,zk⟩
  exact ⟨z,⟨zs,fun e => b ⟨e,n⟩ zk⟩,rfl⟩

private lemma Reach.draw (h : Reach f) (j : Reach g) (meet : ¬ Disjoint f g) : f ≤ g := by
  intro u hu
  obtain ⟨c,m,rfl⟩ := j.tiled
  obtain ⟨r,rp,b⟩ := (nhds_basis_closedBall.inf_principal {0}ᶜ).mem_iff.mp
    (inter_mem m (mem_map.mp hu))
  let U := c '' (ball 0 r \ {0})
  let K := c '' (closedBall 0 r \ {0})
  have a := (inter_subset_inter_left _ ball_subset_closedBall).trans b
  have o : IsOpen U := c.isOpen_image_of_subset_source
    (isOpen_ball.sdiff isClosed_singleton) (a.trans inter_subset_left)
  have cl : IsClosed K := sealed c j.out (isCompact_closedBall ..) (b.trans inter_subset_left)
  have ku : K ⊆ u := image_subset_iff.mpr (b.trans inter_subset_right)
  have wall : IsCompact (c '' sphere 0 r) := (isCompact_sphere ..).image_of_continuousOn
    (c.continuousOn.mono ((subset_inter sphere_subset_closedBall
      (fun _ w e => (ne_of_mem_sphere w rp.ne') e)).trans (b.trans inter_subset_left)))
  obtain ⟨v,vf,p,t⟩ := h.conn (h.out wall.compl_mem_cocompact)
  have uk : U ⊆ K := image_mono (inter_subset_inter_left _ ball_subset_closedBall)
  have ut : U ∈ tail c := image_mem_map (nhdsWithin_basis_ball.mem_of_mem rp)
  have m : (v ∩ U).Nonempty :=
    not_disjoint_iff_nonempty_inter.mp (fun e => meet (disjoint_of_disjoint_of_mem e vf ut))
  refine mem_of_superset vf
    ((p.subset_of_closure_inter_subset o m ?_).trans (uk.trans ku))
  intro x hx
  obtain ⟨z,⟨hz,n⟩,rfl⟩ := closure_minimal uk cl hx.1
  exact ⟨z,⟨lt_of_le_of_ne hz (fun e => t hx.2 ⟨z,e,rfl⟩),n⟩,rfl⟩

private lemma Reach.eq (h : Reach f) (j : Reach g) (meet : ¬ Disjoint f g) : f = g :=
  (h.draw j meet).antisymm (j.draw h (fun e => meet e.symm))

private lemma cap {F : Set (Filter S)} (fin : F.Finite) (total : sSup F = cocompact S)
    (reach : ∀ l ∈ F, Reach l) :
    Nonempty (Cap S) := by
  have : Finite F := fin
  choose c m h using fun l : F => (reach l l.property).tiled
  refine CoverCompactification.cap (p := c) ⟨m, ?_, ?_⟩
  · intro i j n
    rw [h,h]
    by_contra e
    exact n (Subtype.ext ((reach _ i.property).eq (reach _ j.property) e))
  · simp_rw [h, ← total, sSup_eq_iSup']

private lemma capture {F : Set (Filter S)} (fin : F.Finite) (total : sSup F = cocompact S)
    (reach : ∀ l ∈ F, Reach l) (a : Cap S) {t} (ht : t ∉ range a.ι) :
    a.lee t ∈ F := by
  obtain ⟨c,_,cs,ct,-⟩ := collar a ht univ_mem
  have r : Reach (a.lee t) := ⟨a.lee_escape ht,c,cs.symm ▸ rond_mem,ct⟩
  by_contra n
  have bound : a.lee t ≤ fin.toFinset.sup id :=
    (r.out.trans total.ge).trans
      (sSup_le (fun _ m => Finset.le_sup (f := id) (fin.mem_toFinset.mpr m)))
  refine NeBot.ne inferInstance ((Finset.disjoint_sup_right.mpr ?_).eq_bot_of_le bound)
  intro l m
  have m' := fin.mem_toFinset.mp m
  exact of_not_not fun e => n ((r.eq (reach l m') e).symm ▸ m')

/-! ### Horodisk coordinates -/
open UpperHalfPlane OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve ThinGeometry

private def R (H : ℝ) := Real.exp (-2 * π * H)

private lemma ep (H : ℝ) : 0 < R H := Real.exp_pos _
private lemma en (H : ℝ) : (R H : ℂ) ≠ 0 := by exact_mod_cast (ep H).ne'
private lemma er (H : ℝ) : cuspRadius 1 H = R H := by simp [cuspRadius, R]

private lemma eq_q (H : ℝ) (z : ℍ) : R H * wave H z = q 1 z := by
  rw [wave, q, Nat.cast_one, ← R, mul_div_cancel₀ _ (en H)]

private lemma period (z w : ℍ) : q 1 z = q 1 w ↔ ∃ n : ℤ, z = (n : ℝ) +ᵥ w := by
  rw [q, q, param_eq]
  refine exists_congr fun n => ?_
  rw [UpperHalfPlane.ext_iff, coe_vadd, Complex.ofReal_intCast, Nat.cast_one, mul_one, add_comm]

private lemma wave_image {H : ℝ} (h : 0 < H) :
    wave H '' {z | H < z.im} = rond := by
  ext u
  rw [mem_image]
  have e := qReach.image (by decide : 0 < 1) h.le
  rw [er] at e
  have : (R H : ℂ)*u ∈ ball 0 (R H) \ {0} ↔ u ∈ rond := by
    rw [rond, Set.mem_sdiff, Set.mem_sdiff, mem_ball_zero_iff, mem_ball_zero_iff, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ep H)]
    simp [(ep H).ne', mul_lt_iff_lt_one_right (ep H)]
  rw [← this, ← e, mem_image]
  exact exists_congr fun z => and_congr_right fun _ => by
    change _ ↔ q 1 z = _
    rw [← eq_q H, mul_right_inj' (en H)]

private lemma height (H : ℝ) (z : ℍ) :
    z.im = H + (2 * π)⁻¹ * (-Real.log ‖wave H z‖) := by
  rw [wave, norm_div, Function.Periodic.norm_qParam, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), ← Real.exp_sub, Real.log_exp, coe_im]
  field_simp
  ring

private lemma assemble {p : ℍ → S} (hp : Model .hyp p)
    (a : SL(2, ℝ)) (h : Fan p a) (e : summit p a ≤ cocompact S) :
    Reach (summit p a) ∧
      ∀ (A : Cap S) (t : A.X), t ∉ range A.ι → A.lee t = summit p a →
        ∃ c H f, CuspParametrization A t c H f := by
  let f := p ∘ (a • ·)
  have hol : Hol f := (show Hol p from hp.hol).comp (Axis.smul_hol a)
  have model : Model .hyp f := by
    let b : ℍ ≃ₜ ℍ := Homeomorph.smul a
    exact ⟨hol, (show IsCoveringMap p from hp.cover).comp_homeomorph b,
      (show Function.Surjective p from hp.surj).comp b.surjective⟩
  obtain ⟨j,H,hH,k⟩ := h
  have through : Function.FactorsThrough f (q 1) := by
    intro x y h
    obtain ⟨n,rfl⟩ := (period ..).mp h
    exact j y n
  have : Nonempty S := ⟨p I⟩
  obtain ⟨g,v⟩ := (Function.factorsThrough_iff f).mp through
  let m : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ _ (en H)
  have mu z : m (wave H z) = q 1 z := eq_q H z
  have im := wave_image hH
  have u z : (g ∘ m) (wave H z) = f z := by rw [Function.comp_apply, mu, v]; rfl
  have inj : InjOn (g ∘ m) rond := by
    rw [← im]
    rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ e
    rw [u,u] at e
    exact m.injective (by rw [mu,mu]; exact (period ..).mpr (k z w hz hw e))
  have reg : ∀ x ∈ rond, HolAt (g ∘ m) x := by
    rw [← im]
    rintro _ ⟨z,-,rfl⟩
    have d : HolAt g (m (wave H z)) := by
      rw [mu, ← CuspPlotTheory.q_iff, ← v]
      exact hol z
    exact d.comp _ (holAt_iff_analyticAt.mpr (analyticAt_const.mul analyticAt_id))
  let c := Tile.ofInjOn _ _ (isOpen_ball.sdiff isClosed_singleton) inj reg
  have ct : tail c = summit p a := by
    change map (g ∘ m) (𝓝[≠] 0) = map f atImInfty
    have mz : m 0 = 0 := mul_zero _
    rw [← map_map, m.map_punctured_nhds_eq, mz, v, ← map_map, map_q]
  refine ⟨⟨e,c,rond_mem,ct⟩, fun _ _ ht h => ⟨c,H,f, ⟨ht,rfl,ct.trans h.symm⟩,
    hH, model, im, height H, fun z _ => u z, ?_⟩⟩
  intro z w hz hw
  refine ⟨k z w hz hw, ?_⟩
  rintro ⟨n,rfl⟩
  exact through ((period ..).mpr ⟨n,rfl⟩)

public theorem of_prerequisites [Hull] [Keel] : CuspAreaBounds where
  cusp {S} _ _ _ _ _ {p g} hp hg _ := by
    have surj : Function.Surjective p := hp.surj
    have : ConnectedSpace S := surj.connectedSpace hp.cover.continuous
    obtain ⟨F,fin,total,t⟩ := fans hp hg
    have h (l) (hl : l ∈ F) : Reach l ∧
        ∀ (A : Cap S) (x : A.X), x ∉ range A.ι → A.lee x = l →
          ∃ c H f, CuspParametrization A x c H f := by
      obtain ⟨a,u,rfl⟩ := t l hl
      exact assemble hp a u ((le_sSup hl).trans total.le)
    have r := fun l hl => (h l hl).1
    refine ⟨⟨hp,cap fin total r,by simp⟩, fun a x e => ?_⟩
    exact (h _ (capture fin total r a e)).2 a x e rfl
  scale H B hb := by
    have a : Tendsto (fun z : ℂ => -Real.log ‖z‖) (𝓝[≠] 0) atTop :=
      tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero)
    have b : Tendsto (fun x : ℝ => B * x) atTop atTop := tendsto_id.const_mul_atTop hb
    refine a.eventually (p := fun x =>
      Real.log x ≤ 2 * Real.log (H + B*x) ∧ Real.log (H+B*x) ≤ 2 * Real.log x) ?_
    filter_upwards [eventually_gt_atTop 0,
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (Real.log B + 1)),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2 - 2 * Real.log B)),
      b.eventually ((Real.tendsto_log_comp_add_sub_log H).eventually
        (Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one))]
      with x xp h₁ h₂ h
    rw [add_comm, Real.log_mul hb.ne' xp.ne'] at h
    constructor <;> linarith only [h₁,h₂,h.1,h.2]

end CuspAreaBounds
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
