module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.GraphData
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.CoordinateChanges
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.VariableRadius
import all OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.UniformCollars
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.DiskNaturality
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.Coordinates

/-!
# Small holes estimates

Wrap `DiskReturn.Mist`, transporting to the interleaving strip. Import
all here (coordinated) for its private estimate `reservoirs` and
preparation `prepare`; we get the very same range of variation
for the collar and tile estimates. Adapt its Legal.equi for the
tile part. For the translation constants, cf. `DiskReturn.TranslatedPoints`
`from_coord`; here we go from tile control (itself via that
lemma) back to a bound for any given immersion coordinate in
a neighborhood of the whole diagonal. Use an inverse cost
parameter for compactness (shrinks the variation neighborhood as
well). This pays for allowing the immersion coordinate on an
unspecified neighborhood, not necessarily on all the larger regions.

Updated for `Froth`: use any tester as in the underlying
TranslatedPoints and Mist. Thus able to subsume various other estimates,
such as in Haze (also following there),
and record a translation estimate for metric distance too.
Also include a few replacement proofs intended for Golf:
reuse this, and similarly Reed for a chart from a coordinate.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT ShiftedLattice Set Metric Filter Topology

universe u
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {I : Type}
variable {P : I → Port S} {h M : ℝ}

private theorem UniformPointComparison.mono {h' : ℝ} (le : h' ≤ h) {s t : S} {K K' : ℝ}
    (H : UniformPointComparison.{u} P h s t K) (scale : K ≤ K') : UniformPointComparison.{u} P h' s t K' := by
  intro r he X _ _ _ c ht a f hf R hr ha
  exact ht.relax (H r (fun i => (he i).trans le) ht hf hr ha)
    (mul_le_mul_of_nonneg_left scale hr)

private theorem blanket (H : Harbor.{u} P h M) : Blanket.{u} P h M where
  legal := H.legal
  plus := H.outer
  collar hf _ hr ha i _ hs z :=
    let b := H.calm.tested tester_call hf hr (fun i j => (strip_iff.mp (ha i j)).2.le) i hs z
    strip_iff.mpr ⟨b.2.1.antisymm (call_nonneg ..), b.1.antisymm (call_nonneg ..)⟩

/-- Constant buffer near a point inside one hole, with variation slack. -/
private theorem stale (hp : Legal P) {x : S} (hx : x ∉ sea P) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ w in 𝓝 (x,x), UniformPointComparison.{u} P d w.1 w.2 0 := by
  rw [mem_sea] at hx
  simp only [not_forall, not_not] at hx
  obtain ⟨i,z,hz,rfl⟩ := hx
  have cont : ContinuousAt (fun d => ((P i).add (-d)).radius) 0 := by
    simp only [Port.radius_add]; fun_prop
  obtain ⟨d,hd,disk⟩ := ((eventually_mem_nhdsWithin).and
      (cont.continuousWithinAt (lt_mem_nhds
        (show dist z 0 < _ from by simpa using hz))) :
      ∀ᶠ d in 𝓝[>] (0:ℝ), d ∈ Ioi 0 ∧ dist z 0 < ((P i).add (-d)).radius).exists
  have rim := ((hp.sound i).down (neg_nonpos.mpr hd.le)).core_open.mem_nhds ⟨z,disk,rfl⟩
  refine ⟨d,hd,?_⟩
  filter_upwards [prod_mem_nhds rim rim] with w hw
  intro r he X _ _ _ c ht a f hf R hr ha
  have b := ((P i).add (-d)).core_subset_disk.trans ((P i).disk_mono (abs_le.mp (he i)).1)
  rw [hf.eq i (b hw.1), hf.eq i (b hw.2), mul_zero]
  exact ht.self _

private theorem RadiusBounds.harbors (H : RadiusBounds.{u} P h M)
    (r : I → ℝ) (hr : ∀ i, |r i| ≤ h) : Harbor.{u} (widen P r) h M :=
  ⟨H.wide, H.pos, (H.calm r hr).1, (H.calm r hr).2⟩

private theorem UniformPointComparison.shields {s t : S} {K : ℝ}
    (H : UniformPointComparison.{u} P h s t K) : Shields.{u} P h s t K := by
  intro r he X _ _ _ _ _ _ _ _ _ a f hf R hr ha
  refine strip_iff.mpr ⟨le_antisymm ?_ (call_nonneg ..), le_antisymm ?_ (call_nonneg ..)⟩
  · exact H r he tester_call.swap hf hr fun i j => (strip_iff.mp (ha i j)).1.le
  · exact H r he tester_call hf hr fun i j => (strip_iff.mp (ha i j)).2.le

variable [IsSurface S] [CompactSpace S]

private theorem furnish (hp : Legal P) (wide : 0 < h) (pos : 0 < M)
    (cold : ∀ r : I → ℝ, (∀ i, |r i| ≤ h) → Harbor.{u} (widen P r) h M)
    (tile : ∀ t : Tile S, ∀ z ∈ t.source, ∃ C : ℝ, 0 < C ∧ ∀ᶠ w in 𝓝 (z,z),
      UniformPointComparison.{u} P h (t w.1) (t w.2) (C * dist w.1 w.2)) :
    RadiusBounds.{u} P h M where
  wide := wide
  pos := pos
  calm r hr := ⟨(cold r hr).outer, (cold r hr).calm⟩
  tile := tile
  translate g hg := by
    have main : ∀ᶠ v in 𝓝ˢ (diagonal S) ×ˢ 𝓝[>] (0:ℝ),
        UniformPointComparison.{u} P v.2 v.1.1 v.1.2 (v.2⁻¹ * dist (g v.1.1) (g v.1.2)) := by
      apply isCompact_diagonal.mem_nhdsSet_prod_of_forall
      rintro ⟨x,y⟩ (rfl : x = y)
      by_cases hx : x ∈ sea P
      · obtain ⟨t,xt,rfl⟩ := (hg x hx).tile
        obtain ⟨C,c,b⟩ := tile t _ (t.map_target xt)
        have here := t.open_target.mem_nhds xt
        have cont := t.symm.continuousAt xt
        filter_upwards [prod_mem_prod
          (inter_mem (prod_mem_nhds here here) ((cont.prodMap_nhds cont) b))
          (inter_mem (Ioc_mem_nhdsGT wide) (tendsto_inv_nhdsGT_zero (eventually_ge_atTop C)))]
          with v hv
        have localCost : UniformPointComparison.{u} P h (t (t.symm v.1.1)) (t (t.symm v.1.2)) _ := hv.1.2
        rw [t.right_inv hv.1.1.1, t.right_inv hv.1.1.2] at localCost
        exact localCost.mono hv.2.1.2 (mul_le_mul_of_nonneg_right hv.2.2 dist_nonneg)
      · obtain ⟨d,hd,b⟩ := stale.{u} hp hx
        filter_upwards [prod_mem_prod b (Ioc_mem_nhdsGT hd)] with v hv
        exact UniformPointComparison.mono hv.2.2 hv.1 (mul_nonneg (inv_nonneg.mpr hv.2.1.le) dist_nonneg)
    obtain ⟨k,hk,l,hl,s⟩ := mem_prod_iff.mp main
    obtain ⟨d,hd,dl⟩ := Filter.nonempty_of_mem (inter_mem (Ioc_mem_nhdsGT wide) hl)
    exact ⟨d,hd,d⁻¹,inv_pos.mpr hd.1,mem_of_superset hk (fun x hx => @s (x,d) ⟨hx,dl⟩)⟩

public theorem Froth.of_prerequisites : MeromorphicJets.ImmersionExistence → Froth.{u} := by
  intro springs
  refine ⟨?_, @Tester.distance⟩
  intro S top charts surf compact I finite P hp
  obtain ⟨Q,h,H,e⟩ := prepare hp
  obtain ⟨M,pos,build⟩ := reservoirs.{u} H
  refine ⟨h,M,furnish hp H.pos pos ?_ ?_⟩
  · intro r hr
    obtain ⟨s,hs,he⟩ := e r hr
    rw [← he]
    exact build s hs
  intro t z hz
  obtain ⟨C,k,hk,b⟩ := H.tile.{u} t hz
  refine ⟨max C 1, one_pos.trans_le (le_max_right ..), ?_⟩
  filter_upwards [prod_mem_nhds hk hk]
  rintro ⟨x,y⟩ ⟨hx,hy⟩ r hr
  obtain ⟨s,hs,he⟩ := e r hr
  rw [← he]
  intro X _ _ _ c ht a f hf R hr ha
  exact (b x hx y hy).mono (mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg)
    ⟨s,hs,X,c,ht,a,f,hf,R,hr,ha⟩

public theorem TileGuard.of_prerequisites : MeromorphicJets.ImmersionExistence → TileGuard.{u} := by
  intro springs S top charts surf compact I finite P hp
  obtain ⟨h,M,H⟩ := (Froth.of_prerequisites.{u} springs).exists_radiusBounds hp
  refine ⟨h,M,H.wide,H.pos,fun r hr => blanket (H.harbors r hr), ?_, ?_⟩
  · intro t z hz
    obtain ⟨C,c,b⟩ := H.tile t z hz
    exact ⟨C,c,b.mono fun _ => UniformPointComparison.shields⟩
  · intro g hg
    obtain ⟨d,dpos,C,c,b⟩ := H.translate g hg
    exact ⟨d,dpos,C,c,b.mono fun _ => UniformPointComparison.shields⟩

/-! ## Reuse for Golf -/

private theorem harborsReuse : type_of% (@Legal.harbors.{u}) := by
  intro S _ _ I P _ _ _ springs hp
  obtain ⟨h,M,H⟩ := (Froth.of_prerequisites.{u} springs).exists_radiusBounds hp
  exact ⟨h,M,H.wide,H.pos,H.harbors⟩

private theorem equiReuse : type_of% (@Legal.equi.{u}) := by
  intro S _ _ I P _ _ _ springs hp t z hz
  obtain ⟨h,M,H⟩ := (Froth.of_prerequisites.{u} springs).exists_radiusBounds hp
  obtain ⟨C,c,b⟩ := H.tile t z hz
  rw [nhds_prod_eq] at b
  obtain ⟨k,hk,B⟩ := mem_prod_self_iff.mp b
  refine ⟨C,c,k,hk,?_⟩
  intro X _ _ _ c ht a f hf D hd ha x hx y hy
  rw [mul_comm _ D, mul_assoc]
  exact B (show (x,y) ∈ _ from ⟨hx,hy⟩) 0 (fun _ => by simpa using H.wide.le)
    ht (by rwa [widen_zero]) hd ha

-- For TranslatedPoints.inverse
omit [CompactSpace S] in
private theorem inverseReuse {g : S → ℂ} {x : S} (hg : MeromorphicJets.Coord g x) :
    ∃ e : ℂ → S, e (g x) = x ∧
      (∀ᶠ y in 𝓝 x, e (g y) = y) ∧
      ∀ᶠ z in 𝓝 (g x), HolAt e z ∧ g (e z) = z := by
  obtain ⟨t,hx,rfl⟩ := hg.tile
  exact ⟨t,t.right_inv hx,
    (t.open_target.eventually_mem hx).mono fun _ hy => t.right_inv hy,
    (t.open_source.eventually_mem (t.map_target hx)).mono fun _ hz => ⟨t.hol hz,t.left_inv hz⟩⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
open SurfaceMetric MeromorphicJets

/-! ## Change of radii -/

public theorem Ink.of_prerequisites : Streams → Ink := by
  intro streams S _ _ _ _ I _ P hp s good e n a
  classical
  constructor
  · intro f hf
    refine ⟨hf.regular, fun i => ?_⟩
    let t : ℂ := Real.exp (e i)
    have w (z) : place (widen P e i) z = place (P i) (t * z) := by
      simp [place, widen_apply, Port.radius_add, t, mul_assoc]
    have c (k : Fin n) (z : ℂ) :
        changeModes e a (i,k) / z ^ (k.val+1) = a (i,k) / (t*z) ^ (k.val+1) := by
      unfold changeModes
      rw [Real.exp_neg, Real.exp_mul, ← Nat.cast_add_one, Real.rpow_natCast,
        Complex.ofReal_inv, Complex.ofReal_pow, mul_pow]
      rw [div_mul_eq_div_div, mul_comm _ (a _), ← div_eq_mul_inv]
    simp_rw [w, c]
    have h := hf.poles i
    have p : AnalyticAt ℂ (fun z : ℂ => t*z) 0 := analyticAt_const.mul analyticAt_id
    rw [show (0 : ℂ) = (fun z : ℂ => t*z) 0 by simp] at h
    exact h.comp p
  · intro i k
    unfold Seed.response
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have m := (streams.current hp good).scale e i j.1 k j.2
    change s.G (widen P e) i j.1 k j.2 = _ at m
    rw [m, changeModes, Real.exp_add, Real.exp_neg]
    rw [Complex.ofReal_mul, Complex.ofReal_inv]
    field_simp

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
