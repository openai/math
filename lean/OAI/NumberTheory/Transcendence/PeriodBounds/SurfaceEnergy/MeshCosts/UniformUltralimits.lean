module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FaceConvergence
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.LocalDensity
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Triangle

/-!
# Pointwise to uniform in UL
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open Filter
open scoped Topology
universe u v

variable {κ : Type u} {X : κ → Type v} [∀ i, MetricSpace (X i)]
  {U : Ultrafilter κ} {o : ∀ i, X i}

section
variable {A : ∀ i, ℂ → X i} {f : ℂ → UL U o}

lemma Tow.lipschitzOnWith (h : Tow A f) {L}
    (hL : ∀ᶠ i in U, LipschitzOnWith L (A i) patch) :
    LipschitzOnWith L f patch := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  exact le_of_tendsto ((h.point x hx).dist (h.point y hy))
    (hL.mono fun _ hi => hi.dist_le_mul _ hx _ hy)

lemma Tow.thick (h : Tow A f) : Thick f := by
  obtain ⟨L,hL⟩ := h.lip
  exact ⟨L,h.lipschitzOnWith hL⟩

lemma Tow.thick_ev (h : Tow A f) : ∀ᶠ i in U, Thick (A i) := by
  obtain ⟨L,hL⟩ := h.lip
  exact hL.mono fun _ hi => ⟨L,hi⟩

lemma Tow.limC (h : Tow A f) :
    UL.LimC (fun i => patch.domRestrict (A i)) (patch.domRestrict f) := by
  intro s t ht
  obtain ⟨L,hL⟩ := h.lip
  apply (h.point t t.2).congr_dist
  have d := (continuous_subtype_val.tendsto t).comp ht
  have u := ((tendsto_const_nhds (x := (t : ℂ))).dist d).const_mul (L : ℝ)
  rw [dist_self, mul_zero] at u
  exact squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (hL.mono fun i hi => hi.dist_le_mul _ t.2 _ (s i).2) u

end

variable {ι : Type} {A : ∀ i, ι → ℂ → X i} {f : ι → ℂ → UL U o}

lemma Ends.tow (h : Ends A f) (j) : Tow (fun i => A i j) (f j) where
  lip := by
    obtain ⟨L,hL⟩ := h.lip
    exact ⟨L,hL.mono fun _ hi => hi j⟩
  point := h.point j

lemma Ends.faceLip (h : Ends A f) : ∃ L, FaceLip L f := by
  obtain ⟨L,hL⟩ := h.lip
  exact ⟨L, fun j => (h.tow j).lipschitzOnWith (hL.mono fun _ hi => hi j)⟩

lemma Ends.descends [Finite ι] {S : Type} [TopologicalSpace S] [T2Space S]
    {M : Mesh ι} {p : ι → ℂ → S} (hp : M.Presents p) (h : Ends A f)
    {G : ∀ i, S → X i} {F : S → UL U o}
    (hG : ∀ᶠ i in U, ∀ j, EqOn (G i ∘ p j) (A i j) patch)
    (hF : ∀ j, EqOn (F ∘ p j) (f j) patch) :
    UL.LimC G F := by
  intro s t ht
  choose j z hz he using fun i => hp.surj (s i)
  obtain ⟨k,hk⟩ : ∃ k, ∀ᶠ i in U, j i = k := by
    by_contra! hne
    obtain ⟨i,hi⟩ := (eventually_all.mpr hne).exists
    exact hi _ rfl
  let w i : patch := ⟨z i,hz i⟩
  have : CompactSpace (patch : Set ℂ) := isCompact_iff_compactSpace.mp isCompact_patch
  have : Nonempty patch := ⟨w hk.exists.choose⟩
  let a := (U.map w).lim
  have d : Tendsto w U (𝓝 a) := (U.map w).le_nhds_lim
  have eq : ∀ᶠ i in U, p k (w i) = s i := hk.mono fun i hi => by rw [← hi]; exact he i
  have et := tendsto_nhds_unique ((((hp.continuous k).domRestrict.tendsto a).comp d).congr' eq) ht
  change p k a = t at et
  rw [← et, show F (p k a) = f k a from hF k a.2]
  refine ((h.tow k).limC d).congr ?_
  filter_upwards [hG,eq] with i hi ei
  rw [← ei]
  exact (hi k (w i).2).symm

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
