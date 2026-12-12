module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.AreaBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.IsometricTargets
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.GlobalDensity

/-!
# Characterizing preservation of a form by triangle totals
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open Filter
open scoped ContDiff

universe u v
variable {X : Type u} [MetricSpace X] {B C : Form X}

lemma roof_self (h : B.Local) : Roof B B := by
  intro f p
  have he : ContDiffOn ℝ ∞ (· + p.a) p.s := by fun_prop
  have d (z : ℂ) : (fderiv ℝ (· + p.a) z).det = 1 := by
    rw [fderiv_add_const, fderiv_fun_id]
    exact LinearMap.det_id
  simpa only [d, mul_one, EventuallyEq] using h.natural p.isOpen isOpen_interior p.lands he
    (by simp only [d]; simp) p.thick.loc p.eqOn

lemma uniquely [CuspComparison.{u}] [Space X] [CompleteSpace X] [Nonempty X] [Drops.{u}]
    (h : B.Local) (h' : C.Local) (he : ∀ ⦃f⦄, Thick f → B.total f patch = C.total f patch)
    {s : Set ℂ} (hs : IsOpen s) {f : ℂ → X} (hf : LocallyLipschitzOn s f) :
    B.beta f =ᵐ[volume.restrict s] C.beta f := by
  refine ae_here fun z hz => ?_
  obtain ⟨p,hp⟩ := Chapel.cover hs hf hz
  exact ⟨_, p.isOpen, hp, (roof_self h p).trans (EventuallyEq.trans
    (p.shift (Drops.unique (as_drop h) (as_drop h') he p.thick)) (roof_self h' p).symm)⟩

variable {Y : Type v} [MetricSpace Y] {D : Form Y} {g : X → Y}

omit [MetricSpace Y] in
lemma beta_post (hm : B.MapsTo D g) {f} (hf : Thick f) :
    D.beta (g ∘ f) =ᵐ[volume.restrict patch] B.beta f := by
  rw [vol_patch]
  exact hm isOpen_interior hf.loc

omit [MetricSpace Y] in
lemma total_post (hm : B.MapsTo D g) {f} (hf : Thick f) :
    D.total (g ∘ f) patch = B.total f patch :=
  integral_congr_ae (beta_post hm hf)

lemma energy_post [Scale.{u,v}] (hg : Isometry g) (f) (a) (s) :
    energy a (g ∘ f) s = energy a f s := by
  simpa using ((draws_one hg).energy_eq a f s).symm

lemma faceJ_post [Scale.{u,v}] (hg : Isometry g) (hm : B.MapsTo D g)
    {f} (hf : Thick f) (b a) :
    D.faceJ b a (g ∘ f) = B.faceJ b a f := by
  rw [Form.faceJ, Form.faceJ, energy_post hg, total_post hm hf]

lemma preserves [CuspComparison.{u}] [Scale.{u,v}] [Space X] [CompleteSpace X] [Nonempty X] [Drops.{u}]
    (h : B.Local) (h' : D.Local) (hg : Isometry g)
    (he : ∀ ⦃f⦄, Thick f → D.total (g ∘ f) patch = B.total f patch) : B.MapsTo D g := by
  have he' : ∀ ⦃f⦄, Thick f → (drawn D g 1).total f patch = B.total f patch := by
    intro f hf
    rw [← he hf]
    simp [drawn,Form.total]
  intro s f hs hf
  simpa [drawn, EventuallyEq] using uniquely ((draws_one hg).isLocal h') h he' hs hf

theorem Sealed.of_prerequisites [CuspComparison.{u}] [CuspComparison.{v}] [Scale.{u,v}] [Drops.{u}] : Sealed.{u,v} where
  criterion h h' _ hg := by
    refine ⟨fun hm _ _ hf => total_post hm ⟨_,hf⟩, fun he => preserves.{u,v} h h' hg ?_⟩
    rintro _ ⟨_,hf⟩
    exact he hf
  congr _ h' _ hg hm _ _ _ _ _ hf _ hk := by
    have ht := Thick.post ⟨_,hf⟩ hg.lipschitzWith
    rw [← (as_drop h').total_congr ht hk.symm, ← (as_drop h').faceJ_congr ht hk.symm]
    exact ⟨total_post hm ⟨_,hf⟩, faceJ_post hg hm ⟨_,hf⟩ _ _⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
