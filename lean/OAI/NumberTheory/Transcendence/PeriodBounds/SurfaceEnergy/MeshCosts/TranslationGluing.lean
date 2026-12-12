module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.PlanarExtension

/-!
# Translation gluing

To globalize a pre-form: glue its densities, given on fields in triangle
coordinates, to density operations on the plane.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open Filter TopologicalSpace Set MeasureTheory MetricMesh
open scoped NNReal

open scoped ContDiff

variable {X : Type*} [PseudoMetricSpace X]
    {f g : ℂ → X} {B C : Form X}

def Chapel.read (p : Chapel f) (B : Form X) (z : ℂ) : ℝ :=
  B.beta p.g (z + p.a)

/-- Two chapel representations, compared after smooth regular reparametrization. -/
lemma Fit.change (h : Fit B) (p : Chapel f) (q : Chapel g)
    {s : Set ℂ} (hs : IsOpen s) (hp : s ⊆ p.s)
    {e : ℂ → ℂ} (m : MapsTo e s q.s)
    (he : ContDiffOn ℝ ∞ e s) (hde : ∀ z ∈ s, (fderiv ℝ e z).det ≠ 0)
    (eq : EqOn f (g ∘ e) s) :
    ∀ᵐ z ∂volume.restrict s, p.read B z = q.read B (e z) * (fderiv ℝ e z).det := by
  let t := (· - p.a) ⁻¹' s
  have ht : IsOpen t := hs.preimage (continuous_sub_right p.a)
  have ti : t ⊆ interior patch := fun z hz => by
    simpa using p.lands (hp (show z - p.a ∈ s from hz))
  let k z := e (z - p.a) + q.a
  have km : MapsTo k t (interior patch) := fun _ hz => q.lands (m hz)
  have hk : ContDiffOn ℝ ∞ k t :=
    (he.comp (by fun_prop) (mapsTo_preimage _ _)).add contDiffOn_const
  have de (z) : fderiv ℝ k z = fderiv ℝ e (z - p.a) := by
    rw [show k = fun z => e (z - p.a) + q.a from rfl, fderiv_add_const, fderiv_comp_sub]
  have ke : EqOn p.g (q.g ∘ k) t := by
    intro z hz
    change z - p.a ∈ s at hz
    simpa [k] using ((p.eqOn (hp hz)).symm.trans (eq hz)).trans (q.eqOn (m hz))
  have ae := h.natural p.thick q.thick ht ti km hk
    (fun z hz => by rw [de]; exact hde _ hz) ke
  rw [ae_restrict_iff' ht.measurableSet] at ae
  rw [ae_restrict_iff' hs.measurableSet]
  filter_upwards [(measurePreserving_add_right volume p.a).quasiMeasurePreserving.ae ae]
    with z hz
  intro zs
  specialize hz (show z+p.a-p.a ∈ s from by simpa)
  rw [de] at hz
  simpa [k, Chapel.read] using hz

lemma Fit.agree (h : Fit B) (p q : Chapel f) :
    p.read B =ᵐ[volume.restrict (p.s ∩ q.s)] q.read B := by
  have d (z : ℂ) : (fderiv ℝ id z).det = 1 := by
    rw [fderiv_id]
    exact LinearMap.det_id
  simpa only [d, mul_one, id_eq, EventuallyEq] using h.change p q (p.isOpen.inter q.isOpen)
    inter_subset_left (e := id) (fun _ hz => hz.2) contDiffOn_id
    (by simp only [d]; simp) (fun _ _ => rfl)

/-- Put a density over every chapel. No claims off chapels. -/
lemma Fit.roof (h : Fit B) : ∃ C, Roof B C := by
  classical
  suffices h' : ∀ (f : ℂ → X), ∃ r, ∀ p : Chapel f, r =ᵐ[volume.restrict p.s] p.read B by
    choose r hr using h'
    exact ⟨⟨r⟩, hr⟩
  intro f
  obtain ⟨K,hK,e⟩ := isOpen_iUnion_countable (fun p : Chapel f => p.s) Chapel.isOpen
  let := hK.to_subtype
  refine ⟨fun z => if hz : ∃ q : K, z ∈ q.val.s then hz.choose.val.read B z else 0, fun p => ?_⟩
  rw [Filter.EventuallyEq, ae_restrict_iff' p.isOpen.measurableSet]
  filter_upwards [ae_all_iff.mpr fun q : K =>
    (ae_restrict_iff' (q.val.isOpen.inter p.isOpen).measurableSet).mp (h.agree q.val p)]
    with z hz
  intro zp
  have zu := e.symm ▸ mem_iUnion.mpr ⟨p,zp⟩
  have zk : ∃ q : K, z ∈ q.val.s := by
    obtain ⟨q,hq,zq⟩ := mem_iUnion₂.mp zu
    exact ⟨⟨q,hq⟩, zq⟩
  rw [dite_eq_left zk]
  exact hz _ ⟨zk.choose_spec,zp⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
