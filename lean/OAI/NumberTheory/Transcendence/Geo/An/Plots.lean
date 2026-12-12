module

public import OAI.NumberTheory.Transcendence.Geo.An.Basic
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Plots

/-!
# Smooth and holomorphic plots on complex points

The absolute topology on complex points has an enhancement with smooth and
holomorphic plots. Like the topology this is functorial and final for maps
from affine tests `Sp R`. On an affine test one considers all the coordinates
from the ring. It induces plots on each relative complex point space
`π.An s` by the usual subtype instance.

On singular and nonreduced varieties this captures maps **from** manifolds.
Do not expect functions regular on plots to be the correct structure sheaf.
-/

@[expose] public section

noncomputable section

open CategoryTheory Filter Topology OAI.NumberTheory.Transcendence.Analytic

namespace AlgebraicGeometry

variable {X Y S S' : Scheme.{0}} {k : Reg}

namespace Scheme.pt

instance complexPlots : Plots (X.pt ℂ) where
  PlotAt k _ p t :=
    ∃ (R : Type) (_ : CommRing R) (g : Sp R ⟶ X) (q : _ → (Sp R).pt ℂ),
      p =ᶠ[𝓝 t] g.pt ∘ q ∧
      RegAt k (fun z => ((q z).toRingHom : R → ℂ)) t
  congr := by
    rintro _ _ _ _ _ ⟨R, i, g, q, h, hq⟩ e
    exact ⟨R, i, g, q, e.symm.trans h, hq⟩
  eventually := by
    rintro _ _ _ _ ⟨R, i, g, q, h, hq⟩
    filter_upwards [eventually_eventually_nhds.mpr h, hq.eventually] with _ e a
    exact ⟨R, i, g, q, e, a⟩
  continuousAt := by
    rintro _ _ _ t ⟨R, i, g, q, h, hq⟩
    have hc : ContinuousAt q t :=
      (Sp.isEmbedding_toRingHom R).continuousAt_iff.mpr hq.continuousAt
    exact (g.continuous_pt.continuousAt.comp hc).congr h.symm
  const := by
    intro _ _ _ c
    refine ⟨ℂ, inferInstance, c.hom, fun _ => ⟨𝟙 _⟩, .of_forall fun _ => ?_, regAt_const⟩
    exact Scheme.pt.ext (Category.id_comp _).symm
  mono := by
    rintro _ _ _ _ _ ⟨R, i, g, q, h, hq⟩ he
    exact ⟨R, i, g, q, h, hq.mono he⟩
  precomp := by
    rintro _ _ _ _ v _ ⟨R, i, g, q, h, hq⟩ hv
    exact ⟨R, i, g, q ∘ v, hv.continuousAt.tendsto.eventually h,
      hq.comp hv.regAt⟩

end Scheme.pt

namespace Scheme.Hom

@[fun_prop]
theorem regAt_pt (f : X ⟶ Y) (x : X.pt ℂ) : RegAt k f.pt x := by
  refine Eventually.of_forall fun _ => ⟨f.continuous_pt.continuousAt, ?_⟩
  rintro _ _ _ _ _ _ ⟨R, i, g, q, h, hq⟩
  refine ⟨R, i, g ≫ f, q, ?_, hq⟩
  filter_upwards [h] with z hz
  rw [Function.comp_apply, hz, Function.comp_apply, Function.comp_apply, pt.pt_comp]

variable (f : X ⟶ Y) {π : X ⟶ S} {s : S.pt ℂ}

@[fun_prop]
theorem regAt_anOf {π' : Y ⟶ S'} {s' : S'.pt ℂ}
    (h : ∀ x : π.An s, π'.pt (f.pt x.1) = s') (x : π.An s) :
    RegAt k (f.anOf h) x :=
  regAt_subtype.mpr ((f.regAt_pt _).comp regAt_subtype_val)

@[fun_prop]
theorem regAt_anSq {π' : Y ⟶ S'} {s' : S'.pt ℂ}
    (g : S ⟶ S') (w : f ≫ π' = π ≫ g) (hs : g.pt s = s') (x : π.An s) :
    RegAt k (f.anSq g w hs) x := f.regAt_anOf _ x

@[fun_prop]
theorem regAt_an {π' : Y ⟶ S} (w : f ≫ π' = π) (x : π.An s) :
    RegAt k (f.an w) x := f.regAt_anOf _ x

end Scheme.Hom

namespace Sp

variable {R : Type} [CommRing R]

theorem regAt_toRingHom_apply (x : (Sp R).pt ℂ) (r : R) :
    RegAt k (fun y => y.toRingHom r) x := by
  refine Eventually.of_forall fun _ => ⟨(continuous_toRingHom_apply R r).continuousAt, ?_⟩
  rintro _ _ _ _ _ _ ⟨A, i, g, q, h, hq⟩
  refine (hq.apply (Sp.pre g r)).plotAt.congr ?_
  filter_upwards [h] with z hz
  rw [Function.comp_apply, hz, Function.comp_apply]
  conv_rhs => rw [← Sp.map_pre g, Sp.map_pt, Sp.toRingHom_pt]
  rfl

theorem regAt_toRingHom (x : (Sp R).pt ℂ) :
    RegAt k (fun y => (y.toRingHom : R → ℂ)) x :=
  regAt_pi'.mpr (Eventually.of_forall fun _ _ => regAt_toRingHom_apply _ _)

variable {T : Type*} [TopologicalSpace T] [Plots T] {t : T}

theorem regAt_point_iff {x : T → (Sp R).pt ℂ} :
    RegAt k x t ↔ RegAt k (fun t => ((x t).toRingHom : R → ℂ)) t := by
  refine ⟨fun hx => (regAt_toRingHom _).comp hx, fun h => ?_⟩
  filter_upwards [h.eventually] with a ha
  refine ⟨(isEmbedding_toRingHom R).continuousAt_iff.mpr ha.continuousAt, ?_⟩
  rintro _ hk _ p _ rfl hp
  exact ⟨R, inferInstance, 𝟙 _, x ∘ p,
    .of_forall fun _ => (Scheme.pt.pt_id _).symm,
    (ha.mono hk).comp hp.regAt⟩

theorem regAt_pt_iff {x : T → R →+* ℂ} :
    RegAt k (fun t => Sp.pt (x t)) t ↔ RegAt k (fun t => (x t : R → ℂ)) t := by
  rw [regAt_point_iff]
  simp only [Sp.toRingHom_pt]

theorem regOn_point_iff {s : Set T} (hs : IsOpen s) {x : T → (Sp R).pt ℂ} :
    RegOn k x s ↔ ∀ r : R, RegOn k (fun t => (x t).toRingHom r) s := by
  simp only [RegOn, regAt_point_iff, regAt_pi']
  exact ⟨fun h r _ ht => (h ht).self_of_nhds r,
    fun h _ ht => (hs.eventually_mem ht).mono fun _ hu r => h r hu⟩

theorem regOn_pt_iff {s : Set T} (hs : IsOpen s) {x : T → R →+* ℂ} :
    RegOn k (fun t => Sp.pt (x t)) s ↔ ∀ r : R, RegOn k (fun t => x t r) s := by
  rw [regOn_point_iff hs]
  simp only [Sp.toRingHom_pt]

end Sp

end AlgebraicGeometry
