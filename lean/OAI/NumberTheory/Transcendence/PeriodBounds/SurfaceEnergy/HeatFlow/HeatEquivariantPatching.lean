module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatLocalDensities
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.BondDomination

/-!
# Patching an equivariant field over a page
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

variable
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
  {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
  {p : T → S} {g : ConformalMetric S}
  {X : Type*} [MetricSpace X] {ρ : deck p →* (X ≃ᵢ X)}
  {f : T → X}

lemma Page.sew [Hull] (i : Page p) (hp : Reg p) {U K} (hm : Mat U K)
    (hs : U ⊆ i.t.source)
    (hf : Admissible g ρ f) {y : ℂ → X} (hy : LocallyLipschitzOn U y)
    (he : EqOn y (f ∘ i.c) (U \ K)) :
    ∃ F : T → X, Admissible g ρ F ∧ EqOn F f (p ⁻¹' (i.t '' K)ᶜ) ∧ EqOn (F ∘ i.c) y U := by
  have h (x : T) : ∃ a : X, (p x ∉ i.t '' K → a = f x) ∧ ∀ z ∈ K, ∀ γ : deck p,
      γ.val (i.c z) = x → a = ρ γ (y z) := by
    by_cases hx : p x ∈ i.t '' K
    · obtain ⟨z,hz,hx⟩ := hx
      obtain ⟨γ,hγ⟩ := hp.transitive ((i.value z).symm.trans hx)
      refine ⟨ρ γ (y z), fun h => (h ⟨_,hz,hx⟩).elim, fun w hw δ hδ => ?_⟩
      have : z = w := i.t.injOn (hs (hm.sub hz)) (hs (hm.sub hw)) (by
        rw [hx, ← hδ, deck_act (p := p), i.value])
      subst w
      rw [Hull.deck_ext hp (hγ.trans hδ.symm)]
    · refine ⟨f x, fun _ => rfl, fun z hz γ hγ => False.elim (hx ?_)⟩
      exact ⟨z,hz,by rw [← hγ, deck_act (p := p), i.value]⟩
  choose F heq hl using h
  have both : EqOn (F ∘ i.c) y U := by
    intro z hz
    by_cases hk : z ∈ K
    · simpa using hl _ z hk 1 rfl
    · rw [he ⟨hz,hk⟩]
      apply heq
      rintro ⟨w,hw,hwz⟩
      exact hk ((i.t.injOn (hs (hm.sub hw)) (hs hz) (hwz.trans (i.value z).symm)) ▸ hw)
  have eqv : Equivariant ρ F := by
    intro γ x
    by_cases hx : p x ∈ i.t '' K
    · obtain ⟨z,hz,hx⟩ := hx
      obtain ⟨δ,hδ⟩ := hp.transitive ((i.value z).symm.trans hx)
      rw [hl _ z hz (γ*δ) (by rw [← hδ]; rfl), hl _ z hz δ hδ, map_mul]
      rfl
    · rw [heq _ (by rwa [deck_act (p := p)]), heq _ hx, hf.eqv]
  refine ⟨F,⟨eqv,?_⟩,heq,both⟩
  obtain ⟨r,hr⟩ := hf.span
  have hc := hm.cp.image_of_continuousOn (i.t.continuousOn.mono (hm.sub.trans hs))
  have out (x : T) (hx : p x ∉ i.t '' K) : g.BondDomination p F x (r.bound g (p x)) :=
    (hr x).congr .rfl (((hp.cover.continuous.tendsto x).eventually_mem
      (hc.isClosed.isOpen_compl.mem_nhds hx)).mono fun _ a => (heq _ a).symm)
  have aux (x : T) : ∃ K', g.BondDomination p F x K' := by
    by_cases hx : p x ∈ i.t '' K
    · obtain ⟨z,hz,hzx⟩ := hx
      obtain ⟨L,s,hz',hl⟩ := switch_loc hy both.symm (hm.sub hz)
      have hb := hs (hm.sub hz)
      refine ⟨L / g.stretch i.t z, ConformalMetric.BondDomination.fiber ?_ eqv hp (hzx.symm.trans (i.value _))⟩
      rw [← ConformalMetric.tension_pre_iff (i.c.map_nhds_eq (i.sub hb)), ← i.coe,
        ConformalMetric.tension_tile i.t hb, div_mul_cancel₀ _ (g.pos i.t hb).ne']
      rw [hm.op.nhdsWithin_eq (hm.sub hz)] at hz'
      exact pitch_of_lipschitzOnWith hl hz'
    · exact ⟨_, out x hx⟩
  have := hp.base_connected
  obtain ⟨A,hA⟩ := eqv.tension_compact hp aux hc
  obtain ⟨s,hs⟩ := Depth.exists_ge g A
  obtain ⟨t,ht⟩ := r.exists_add s g
  refine ⟨t, fun x => ?_⟩
  by_cases hx : p x ∈ i.t '' K
  · exact (hA x hx).mono (((hs _).trans (le_add_of_nonneg_left (r.bound_pos g _).le)).trans (ht _))
  · exact (out x hx).mono ((le_add_of_nonneg_right (s.bound_pos g _).le).trans (ht _))

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
