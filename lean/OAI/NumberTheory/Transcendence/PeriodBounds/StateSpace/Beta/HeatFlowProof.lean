module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.LowerBound
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.DensityPrimitive
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.HeatFlow
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Adapters
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.MenuProof
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SurfaceCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DepthBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatFlowProperties
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatFieldDistance
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatDepthIntegrability
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatFieldSpace

/-!
# Heat and energy
Uses the finite-monodromy canopy and pad cost structure to get heat readiness.
Transfers heat bounds by the walk stability theorem in the common backdrop.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open SurfaceMetric SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel Circuit CAT Filter Topology
open scoped unitInterval

namespace CompatibleLocalPrices
open Heat
open scoped Alphabet

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
  [MeasurableSpace S] [BorelSpace S]
  {g : ConformalMetric S} {k : Kind} {p : k.Plane → S}

section
variable [Digit] [Harbor]

lemma arena [ArenaPricing] [CoverEnergyLaws.{1}] (A : Arena) [A.Spry] {X : Type} [Alphabet X]
    (hp : Fleet k p) (hg : Fits k p g) (ρ : deck p →* Equiv.Perm X) :
    Ready g (A.tariff X) (A.monodromy ρ) :=
  let t := ArenaPricing.tariff A X
  ⟨hp,hg,t.valid,A.mono_wMap _,t.monodromy _,
    (CoverEnergyLaws.canopy (Harbor.coast hp hg) t.valid (A.mono_wMap _) (t.monodromy _)
      (Set.finite_coe_iff.mp (A.mono_finite ρ))).convex⟩

end

-- WOn on univ for the embeddings, as Heat.Travel.
private lemma whole {X Y : Type 1} [MetricSpace X] [MetricSpace Y] [WSpace X] [WSpace Y]
    {f : X → Y} (h : WMap f) : WOn Set.univ f :=
  ⟨isClosed_univ,fun _ _ => trivial,h.continuous.continuousOn,fun u v _ => h.map u v⟩

open StateSpace

variable [Digit]
  {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry] {t : Therm}
  {ι : Type} [Finite ι] {ρ : deck p → Matrix ι ι ℤ} {f : k.Plane → StateSpace A t ι}

abbrev warmRows (f : k.Plane → StateSpace A t ι) (s : ℝ) : Rolls A ι k.Plane :=
  fun n => flow (radialRows f n) s

structure CostApproximation (hf : House g ρ f) (s : ℝ) : Prop where
  house : House g ρ (flow f s)
  rows (n) : A.House g (hf.mono.labels (.radius n)) (warmRows f s n)
  caps (n x) : Arena.Caps t.l t.u (warmRows f s n x)
  uniform : ∃ d : Depth S, ∀ n, d.Span g p (warmRows f s n)
  stable : TendstoLocallyUniformly (fun n x => AmbientSpace.embed t (warmRows f s n x))
    (fun x => (flow f s x).val) atTop

lemma sunrise [ArenaPricing] [CoverEnergyLaws.{1}] [StateCosts] [StateLaws] [Arena.ControlLaw] [PrimitiveCosts]
    [DiskWalkLaws.{1}] [Heat.Bus.{1,1}] [Stove.{1}] [Harbor]
    (hp : Fleet k p) (hg : Fits k p g)
    (hf : House g ρ f) {s : ℝ} (hs : 0 ≤ s) : CostApproximation hf s := by
  have h := Stove.ready (PrimitiveCosts.ready hp hg (fun _ => PrimitiveCosts.palm _ isTariff_tariff) hf.mono) hf.admissible
  let R (n : ℕ) := hf.mono.labels (.radius n)
  have hf' (n) : Admissible g (A.monodromy (R n)) (radialRows f n) :=
    (hf.restrict (Harbor.coast hp hg) (.radius n)).1.admissible
  have hr n := arena A hp hg (R n)
  have h' n := Stove.ready (hr n) (hf' n)
  obtain ⟨d,hd⟩ := hf.span
  have ds n : d.Span g p (radialRows f n) :=
    hd.nonexp (fun x y => (lipschitz_restrict _).dist_le_mul x y |>.trans (by simp))
  refine ⟨(house_iff hf.mono).mpr (h.flow_adm hs), fun n => Arena.house_iff.mpr ((h' n).flow_adm hs),
    fun n => ?_,?_,?_⟩
  · exact (DiskWalkLaws.facts k _).flow_mem (h' n).toLit (Arena.isClosed_caps ..)
      (fun u hu => Arena.caps_wCenter u hu) (fun x => caps_restrict _ (f x)) hs
  · obtain ⟨C,c,u⟩ := Stove.track.{1} d.m s
    refine ⟨{ d with C := C*d.C, pos := mul_pos c d.pos }, fun n x => ?_⟩
    simp only [Depth.bound,mul_assoc]
    exact (u (hr n) (hf' n) d (ds n) rfl).2 s ⟨hs,le_rfl⟩ x
  · have F := Heat.Bus.map h.toLit (whole wMap_val) (fun _ => trivial)
    have G n := Heat.Bus.map (h' n).toLit (whole (AmbientSpace.wMap_embed (t := t) _)) (fun _ => trivial)
    have stab := ((DiskWalkLaws.facts k _).stability (h := StateSpace.val ∘ f)
      (fun n => (G n).1) ?_ (fun x => tendsto_rho (f x))).2 s hs
    · rw [F.2.1 _ hs] at stab
      simp_rw [(G _).2.1 _ hs] at stab
      exact stab
    · intro T
      obtain ⟨C,_,u⟩ := Stove.track.{1} d.m T
      refine ⟨d.bound g ∘ p,C, fun n =>
        (G n).2.2 ?_ _ _ _ (u (hr n) (hf' n) d (ds n) rfl).1⟩
      exact fun _ _ _ _ => ((AmbientSpace.isometry_embed _).dist_eq ..).le

variable {hf : House g ρ f} {s : ℝ}

lemma CostApproximation.lower [StateCosts] (hc : Coast g p) (h : CostApproximation hf s) (b : ℝ)
    (hb : b < price p (flow f s)) : ∀ᶠ n in atTop, b < A.price p (warmRows f s n) := by
  rw [h.house.sup hc] at hb
  obtain ⟨R,hR⟩ := exists_lt_of_lt_ciSup hb
  exact ((StateCosts.counter A (.shore g hc) t ι).lower hf.mono
    (tendsto_atTop.2 Region.eventually_radius) h.rows (fun n x => ⟨t,h.caps n x⟩)
    h.uniform (fun x => (h.stable.tendstoLocallyUniformlyOn).tendsto_at (Set.mem_univ x)) R).2 b hR

lemma CostApproximation.motion [ArenaPricing] [StateCosts] [StateLaws] [Fields.{1}]
    (hc : Coast g p) (h : CostApproximation hf s) (b : ℝ)
    (hb : b < d₂ g p (flow f s) f) :
    ∀ᶠ n in atTop, b < d₂ g p (warmRows f s n) (radialRows f n) := by
  let D n := d₂ g p (warmRows f s n) (radialRows f n)
  let G n := gap p (warmRows f s n) (radialRows f n)
  have tend (x) : Tendsto (fun n => G n x) atTop (𝓝 (gap p (flow f s) f x)) := by
    by_cases e : ∃ y, p y = x
    · simp only [G,gap,dite_eq_left e]
      exact (((h.stable.tendstoLocallyUniformlyOn).tendsto_at (Set.mem_univ e.choose)).dist
        (tendsto_rho (f e.choose))).congr (fun _ => (AmbientSpace.isometry_embed _).dist_eq ..)
    · simp only [G,gap,dite_eq_right e]
      exact tendsto_const_nhds
  by_contra he
  have freq : ∃ᶠ n in atTop, D n ≤ b := (not_eventually.mp he).mono fun _ => not_lt.mp
  obtain ⟨n,hn⟩ := freq.exists
  let l := atTop ⊓ 𝓟 {n | D n ≤ b}
  have : l.NeBot := frequently_iff_neBot.mp freq
  refine hb.not_ge (d₂_bound (l := l) (G := G) g
    (.of_forall fun x => ((tend x).mono_left inf_le_left).pow 2)
    ?_ ((d₂_nonneg ..).trans hn) ?_).2
  · intro i
    obtain ⟨F⟩ := Fields.space (A.monodromy (hf.mono.labels (.radius i))) hc
    exact F.integrable (F.adm (h.rows i).admissible)
      (F.adm (hf.restrict hc (.radius i)).1.admissible)
  · have he : ∀ᶠ i in l, D i ≤ b :=
      mem_inf_of_right (mem_principal.mpr (Set.Subset.refl _))
    refine he.mono fun i hi => ?_
    exact (d₂_sq ..).symm.trans_le (pow_le_pow_left₀ (d₂_nonneg ..) hi _)

end CompatibleLocalPrices

open Heat in
theorem HeatPricing.of_prerequisites [Arena.Facts] [ArenaPricing] [StateCosts] [PrimitiveCosts]
    [StateLaws] [CoverEnergyLaws.{1}] [DiskWalkLaws.{1}] [Heat.Bus.{1,1}] [Stove.{1}] [Fields.{1}] [Harbor] :
    HeatPricing where
  arena A := fun hp hg ρ => CompatibleLocalPrices.arena A hp hg ρ
  pad _ := fun _ => fun hp hg => fun hρ =>
    PrimitiveCosts.ready hp hg (fun _ => PrimitiveCosts.palm _ StateSpace.isTariff_tariff) hρ
  frame _ := fun _ => fun hp hg M hM => fun hρ => fun hτ =>
    PrimitiveCosts.ready_frame hp hg (fun _ => PrimitiveCosts.palm _ StateSpace.isTariff_tariff) M hM hρ hτ
  limits _ := fun hp hg => fun hf => fun hs =>
    let h := CompatibleLocalPrices.sunrise hp hg hf hs
    ⟨h.lower (Harbor.coast hp hg), h.motion (Harbor.coast hp hg)⟩

end OAI.NumberTheory.Transcendence.PeriodBounds
