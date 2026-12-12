module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.EnergyEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FormPreservation

/-!
# Preservation and boundedness
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open Filter

universe u v

section

variable {X : Type u} [MetricSpace X] {Y : Type v} [MetricSpace Y] {Z : Type*}
    {B : Form X} {D : Form Y} {g : X → Y}

lemma compose {L} (hg : LipschitzWith L g) {k : Y → Z} {F : Form Z}
    (h : B.MapsTo D g) (h' : D.MapsTo F k) :
    B.MapsTo F (k ∘ g) := by
  intro _ _ hs hf
  filter_upwards [h hs hf, h' hs (loc_post hf hg)] with _ h₁ h₂ using h₂.trans h₁

variable [Scale.{u,v}]

lemma meshJ_post (hg : Isometry g) (hm : B.MapsTo D g)
    {ι : Type} (M : Mesh ι) (a : Cloth ι)
    {f : ι → ℂ → X} {L} (hf : FaceLip L f) :
    D.meshJ M a (fun i => g ∘ f i) = B.meshJ M a f :=
  tsum_congr fun i => faceJ_post hg hm ⟨_,hf i⟩ _ _

lemma cost_post (hg : Isometry g) (hm : B.MapsTo D g)
    {s} (hs : IsOpen s) {f : ℂ → X} (hf : LocallyLipschitzOn s f) :
    D.cost (g ∘ f) =ᵐ[volume.restrict s] B.cost f := by
  filter_upwards [hm hs hf] with z hz
  rw [Form.cost, Form.cost, hz, Scale.dir (draws_one hg) _ f, one_pow, one_mul]

lemma bill_post (hg : Isometry g) (hm : B.MapsTo D g)
    {T S : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [MeasurableSpace S]
    (q : T → S) {f : T → X} (hf : Lip f) :
    D.bill q (g ∘ f) = B.bill q f := by
  have : HasPaste D.cost q (g ∘ f) = HasPaste B.cost q f := by
    funext μ
    unfold HasPaste
    congr! 6 with t s hs
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hs
      (cost_post hg hm t.open_source (hf t))] with _ h using congrArg _ h
  unfold Form.bill paste
  rw [this]

end

section

variable [CuspComparison.{u}]

lemma faceJ_bound {g : ℂ → Op} (hg : Good g) (L : ℝ≥0) :
    ∃ C : ℝ, ∀ {X : Type u} [MetricSpace X] [Space X] [CompleteSpace X] [Nonempty X]
      {B : Form X} (_ : B.Local) {f : ℂ → X} (_ : LipschitzOnWith L f patch) (b : Bool),
      B.faceJ b g f ∈ Icc 0 C ∧ |B.total f patch| ≤ C := by
  obtain ⟨c,hc⟩ := CuspComparison.bound.{u} hg L
  refine ⟨2 * (∫ _ in patch, c), ?_⟩
  intro X _ _ _ _ B h f hf b
  have th : Thick f := ⟨_, hf⟩
  have he : energy g f patch ≤ ∫ _ in patch, c := integral_mono_ae (CuspComparison.dir hg th)
    (integrableOn_const (hs := isCompact_patch.measure_lt_top.ne)) (hc hf)
  obtain ⟨hl,hu⟩ := (as_drop h).range th b hg
  refine ⟨⟨hl,by linarith⟩,?_⟩
  exact ((as_drop h).bound th).trans ((th.area_le hg).trans (by linarith))

lemma meshJ_bound {ι : Type} [Finite ι] {g : Cloth ι} (hg : Cloth.Smooth g) (L : ℝ≥0) :
    ∃ C : ℝ, ∀ {X : Type u} [MetricSpace X] [Space X] [CompleteSpace X] [Nonempty X]
      {B : Form X} (_ : B.Local) {f : ι → ℂ → X} (_ : FaceLip L f) (M : Mesh ι),
      B.meshJ M g f ∈ Icc 0 C := by
  let := Fintype.ofFinite ι
  choose c hc using fun i => faceJ_bound.{u} (smooth_iff.mp hg i) L
  refine ⟨∑ i, c i, ?_⟩
  intro _ _ _ _ _ _ h _ hf M
  rw [Form.meshJ, tsum_fintype]
  exact ⟨Finset.sum_nonneg fun i _ => (hc i h (hf i) _).1.1,
    Finset.sum_le_sum fun i _ => (hc i h (hf i) _).1.2⟩

end

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
