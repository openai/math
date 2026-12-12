module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.EdgeFormula
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.ChordInterpolation
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.AreaBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.PlanarIntegrals
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.IsometricTargets
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.LipschitzComposition

/-!
# Extend maps to the ring and compute totals
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open Set MeasureTheory MetricMesh Filter
open scoped NNReal

namespace Band

open OAI.NumberTheory.Transcendence.Schanuel CAT

universe u
variable {X : Type u} [MetricSpace X] [Space X] {B : Form X}
    {ι : Type} {f k : ℂ → X}

/-- Extend a map on the model triangle to the plane; along the way
interpolate so it matches a second map at the outer edge. -/
def skirt (f k : ℂ → X) (z) :=
  chord (f (pull z)) (k (pull z)) (projIcc 0 1 zero_le_one (depth z))

lemma skirt_patch (f k : ℂ → X) : EqOn (skirt f k) f patch := by
  intro z hz
  unfold skirt
  rw [depth_zero hz,pull_patch hz,projIcc_left]
  exact chord_zero ..

lemma skirt_far (f k : ℂ → X) :
    EqOn (skirt f k) (skirt k k) (univ \ pad) := by
  intro z hz
  have h : 1 ≤ depth z := (lt_of_not_ge hz.2).le
  unfold skirt
  rw [projIcc_of_right_le _ h]
  change chord _ _ 1 = chord _ _ 1
  rw [chord_one,chord_one]

lemma skirt_lip (hf : Thick f) (hk : Thick k) :
    LocallyLipschitzOn univ (skirt f k) := by
  have h {g : ℂ → X} (hg : Thick g) : LocallyLipschitzOn univ (g ∘ pull) := by
    obtain ⟨_,hg⟩ := hg
    exact ll_comp (fun _ _ => ⟨_, _, self_mem_nhdsWithin, hg⟩) pull_lip
      (fun z _ => pull_mem z)
  exact fuse_loc (h hf) (h hk)
    ((LipschitzWith.projIcc _).comp depth_lip).locallyLipschitz.locallyLipschitzOn

/-- Strip contribution, with orientation. -/
def toll (B : Form X) (M : Mesh ι) (e : Edge ι) (f k : ℂ → X) :=
  M.sign e.1 * B.total (skirt f k) (strap (e.2+2))

lemma toll_rev (B : Form X) (M : Mesh ι) (e : Edge ι) (f k : ℂ → X) :
    toll B M.rev e f k = -toll B M e f k := by
  cases h : M.neg e.1 <;> simp [toll, Mesh.sign,h]

omit [Space X] in
lemma by_latch (h : B.Local) (M : Mesh ι) (e : Edge ι)
    {p q : ℂ → X} (hp : LocallyLipschitzOn univ p)
    (hq : EqOn q (p ∘ latch M e) (lane 2)) :
    M.sign e.1 * B.total p (strap (e.2+2)) = B.total q (strap 2) := by
  rw [← latch_image M e]

  refine total_change h (lane_open _) isOpen_univ hp (latch_smooth M e).contDiffOn
    (fun _ _ => trivial) (fun z _ => ?_) (fun z _ => ?_) (strap_meas _)
    inter_subset_right (latch_injective M e).injOn hq
  all_goals cases hn : M.neg e.1 <;> simp [latch_det,Mesh.sign,hn]

lemma toll_eq (h : B.Local) {M N : Mesh ι} {e e' : Edge ι} {f' k'}
    (hf : Thick f) (hk : Thick k) (hf' : Thick f') (hk' : Thick k')
    {g : X → X} (hg : Isometry g) (hm : B.MapsTo B g)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, f (M.side e t) = g (f' (N.side e' t)) ∧
      k (M.side e t) = g (k' (N.side e' t))) :
    toll B M e f k = toll B N e' f' k' := by
  have hx : B.total (g ∘ skirt f' k') (strap (e'.2+2)) =
      B.total (skirt f' k') (strap (e'.2+2)) :=
    integral_congr_ae (ae_mono (Measure.restrict_mono (subset_univ _) le_rfl)
      (hm isOpen_univ (skirt_lip hf' hk')))
  rw [toll,toll,by_latch h M e (skirt_lip hf hk) (q := _ ∘ latch M e) (fun _ _ => rfl),← hx]
  symm
  refine by_latch h N e' (loc_post (skirt_lip hf' hk') hg.lipschitzWith) (fun z hz => ?_)
  obtain ⟨a,b⟩ := hs _ (wt_mem (pull_mem z) 1)
  simp only [Function.comp_apply,skirt,latch_pull _ _ hz,latch_depth,hg.map_chord,a,b]

lemma pad_integral {u : ℂ → ℝ} (hu : IntegrableOn u pad) :
    (∫ z in pad, u z) =
      (∫ z in patch, u z) + ∑ j : Fin 3, ∫ z in strap (j+2), u z := by
  rw [Measure.restrict_congr_set pad_ae,
    setIntegral_union patch_disjoint (MeasurableSet.iUnion strap_meas)
      (hu.mono_set pad_patch) (hu.mono_set straps_subset),
    integral_iUnion_fintype strap_meas strap_disjoint (fun _ => hu.mono_set inter_subset_left)]
  congr 1
  exact (Equiv.sum_comp (Equiv.addRight 2) (fun j => ∫ z in strap j, u z)).symm

lemma pad_total [CuspComparison.{u}] [CompleteSpace X] [Nonempty X] (h : B.Local)
    (M : Mesh ι) (i : ι) (hf : Thick f) (hk : Thick k) :
    M.sign i * B.total (skirt f k) pad =
      M.sign i * B.total f patch + ∑ j, toll B M (i,j) f k := by
  have he := (as_drop h).total_congr hf (skirt_patch f k).symm
  rw [he]
  have hi := (beta_loc h isOpen_univ (skirt_lip hf hk)).integrableOn_compact_subset
    (subset_univ _) pad_compact
  rw [Form.total,pad_integral hi,mul_add,Finset.mul_sum]
  rfl

end Band

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
