module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.RegularPullback
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.TriangleLocalization
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.TranslationGluing

/-!
# Globalization
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open Filter TopologicalSpace
open scoped ContDiff

universe u

variable {X : Type u} [PseudoMetricSpace X] {f : ℂ → X} {s : Set ℂ} {B C : Form X}

lemma ae_here {P : ℂ → Prop}
    (h : ∀ z ∈ s, ∃ t, IsOpen t ∧ z ∈ t ∧ ∀ᵐ w ∂volume.restrict t, P w) :
    ∀ᵐ z ∂volume.restrict s, P z := by
  choose t ht hin hae using fun x : s => h x x.property
  obtain ⟨K,hK,e⟩ := isOpen_iUnion_countable t ht
  have hs : s ⊆ ⋃ x ∈ K, t x := e.symm ▸ fun z hz => mem_iUnion.mpr ⟨_, hin ⟨z,hz⟩⟩
  exact ae_mono (Measure.restrict_mono hs le_rfl)
    ((ae_restrict_biUnion_iff t hK P).mpr fun x _ => hae x)

lemma loc_comp {g : ℂ → X} {t : Set ℂ} {e : ℂ → ℂ} (hs : IsOpen s)
    (ht : IsOpen t) (m : MapsTo e s t) (he : ContDiffOn ℝ ∞ e s)
    (hf : LocallyLipschitzOn t f) (eq : EqOn g (f ∘ e) s) :
    LocallyLipschitzOn s g := by
  intro x hx
  have h1 : ContDiffAt ℝ 1 e x :=
    (he.contDiffAt (hs.mem_nhds hx)).of_le (by simp)
  obtain ⟨C,u,hu,lu⟩ := h1.exists_lipschitzOnWith
  obtain ⟨D,v,hv,lv⟩ := hf (m hx)
  rw [ht.nhdsWithin_eq (m hx)] at hv
  rw [hs.nhdsWithin_eq hx]
  refine ⟨D*C, s ∩ (u ∩ e ⁻¹' v), inter_mem (hs.mem_nhds hx)
    (inter_mem hu (h1.continuousAt.preimage_mem_nhds hv)), fun _ hy _ hz => ?_⟩
  rw [eq hy.1, eq hz.1]
  exact (lv.comp (lu.mono inter_subset_left) (fun _ h => h.2)) hy.2 hz.2

lemma Chapel.shift (p : Chapel f) {P : ℂ → Prop}
    (h : ∀ᵐ z ∂volume.restrict patch, P z) :
    ∀ᵐ z ∂volume.restrict p.s, P (z + p.a) := by
  have hp : MeasurableSet patch := isClosed_patch.measurableSet
  rw [ae_restrict_iff' hp] at h
  rw [ae_restrict_iff' p.isOpen.measurableSet]
  filter_upwards [(measurePreserving_add_right volume p.a).quasiMeasurePreserving.ae h]
    with z hz
  exact fun h => hz (interior_subset (p.lands h))

lemma Roof.integrable (h : Roof B C) (b : Drop B) (p : Chapel f) :
    IntegrableOn (C.beta f) p.s := by
  have hem : MeasurableEmbedding (· + p.a) := (Homeomorph.addRight p.a).measurableEmbedding
  have hp := ((measurePreserving_add_right volume p.a).integrableOn_comp_preimage hem).mpr
    (b.integrable p.thick)
  have hs : p.s ⊆ (· + p.a) ⁻¹' patch := fun z hz =>
    show z + p.a ∈ patch from interior_subset (p.lands hz)
  exact Integrable.congr (hp.mono_set hs) (h p).symm

lemma Roof.triangle (h : Roof B C) (hf : Thick f) :
    C.beta f =ᵐ[volume.restrict patch] B.beta f := by
  rw [← Measure.restrict_congr_set interior_ae_patch]
  simpa [Thick.chapel] using h hf.chapel

lemma Roof.toLocal [Slide.{u}] [Hop] (h : Roof B C) (b : Fit B) : C.Local where
  aemeasurable _ _ hs hf := by
    apply LocallyIntegrableOn.aestronglyMeasurable _ |>.aemeasurable
    intro z hz
    obtain ⟨p,hp⟩ := Chapel.cover hs hf hz
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (p.isOpen.mem_nhds hp), h.integrable b.toDrop p⟩
  le _ _ hs hf := by
    refine ae_here fun z hz => ?_
    obtain ⟨p,hp⟩ := Chapel.cover hs hf hz
    refine ⟨_, p.isOpen, hp, ?_⟩
    filter_upwards [ae_restrict_mem p.isOpen.measurableSet, h p, p.shift (b.le p.thick)]
      with w hw eq hle
    rw [eq, Slide.jac p hw]
    exact hle
  natural s _ f g e hs ht m he hd hf eq := by
    have hg := loc_comp hs ht m he hf eq
    refine ae_here fun z hz => ?_
    obtain ⟨p,hp⟩ := Chapel.cover hs hg hz
    obtain ⟨q,hq⟩ := Chapel.cover ht hf (m hz)
    let t := p.s ∩ (s ∩ e ⁻¹' q.s)
    have ho : IsOpen t := p.isOpen.inter (he.continuousOn.isOpen_inter_preimage hs q.isOpen)
    have hts : t ⊆ s := fun _ h => h.2.1
    have hmq : MapsTo e t q.s := fun _ h => h.2.2
    have dt := fun w (hw : w ∈ t) => hd w (hts hw)
    refine ⟨t,ho,⟨hp,hz,hq⟩,?_⟩
    filter_upwards [
      ae_mono (Measure.restrict_mono inter_subset_left le_rfl) (h p),
      Hop.ae ho q.isOpen.measurableSet hmq (he.mono hts) dt (h q),
      b.change p q ho inter_subset_left hmq (he.mono hts) dt (eq.mono hts)]
      with w hw hw' ww
    rw [hw, hw']
    exact ww

theorem PlanarExtension.of_prerequisites [Hop] [Slide.{u}] : PlanarExtension.{u} where
  extend h := by
    obtain ⟨C,c⟩ := h.roof
    exact ⟨C, c.toLocal h, fun _ hf => integral_congr_ae (c.triangle hf)⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
