module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.BoundaryParameters
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.IsotopyExtension

/-!
# Filling a triangle after turning the dials on its three edges

*Arithmetic estimates* §C7 (6518), smooth triangulation.

`fill`: given three increasing diffeomorphisms on the three edges of a
triangle, extend to a smooth diffeomorphism of the closed triangle.
One edge at a time; keep height constant. See `Lower.slide`.

This resolves parametrizations once tile edges match as point sets.
Replaces the paper's interpolation, polygon and smallness arguments.
Related: MeshCosts.Tilt interior adjustments; uses MetricMesh.Patch.

Handoff: DialCore for Lower etc., then Kinetic for `fill`. Strengthen
Bindings.fill retaining twirl witnesses as in the original ReseamProof.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation

open Filter Set MetricMesh Topology
open scoped ContDiff

local notation "I" => Icc (0:ℝ) 1
local notation "J" => Ioo (0:ℝ) 1

lemma fill (p : Fin 3 → ℝ → ℝ) (h : ∀ j, Dial (p j)) :
    ∃ F, ShortCalibration F ∧ ∀ j t, t ∈ I → F (edge j t) = edge j (p j t) := by
  have := Kinetic.of_prerequisites
  obtain ⟨m⟩ := Kinetic.extend p (fun j => (h j).smooth.contDiffOn)
    (fun j => ⟨(h j).zero,(h j).one⟩) (fun j x hx => by
      rw [(((h j).smooth.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one x hx))]
      exact (h j).pos hx)
  have b : (1:ℝ) ∈ I := by simp
  refine ⟨_,⟨m.tri.bij b,fun {z} hz => ⟨?_,by simpa using m.signed b hz⟩⟩,
    fun j _ => m.finish j⟩
  exact (m.tri.smooth b hz).comp z (contDiffAt_const.prodMk contDiffAt_id)

variable {F : ℂ → ℂ}

variable {S T ι : Type} [TopologicalSpace S] [TopologicalSpace T]
  {c : Coordinates S} {U : Set S} {π : T → S} {A : Set T}
  {t : ι → ℂ → T} {M : Mesh ι}

omit [TopologicalSpace T] in
lemma SmoothFaceParam.twirl {p} (h : SmoothFaceParam c π A p) (f : ShortCalibration F)
    (fix : ∀ j, F (corner j) = corner j) :
    SmoothFaceParam c π A (p ∘ F) := by
  have r : Sturdy patch F := ⟨fun hz => ⟨_,f.signed hz⟩, f.bij.injOn⟩
  refine ⟨⟨h.block.comp r f.bij.mapsTo, fun j => by
    simpa [fix] using h.vertex j, ?_⟩, ?_⟩
  · intro z hz e
    obtain ⟨j,eq⟩ := h.hit (f.bij.mapsTo hz) e
    exact ⟨j, f.bij.injOn (corner_mem _) hz ((fix j).trans eq)⟩
  · intro a z hz ha
    obtain ⟨g,s,q⟩ := h.model (f.bij.mapsTo hz) ha
    exact ⟨g ∘ F, by simpa using s.comp (f.signed hz),
      q.comp_tendsto ((r.continuous z hz).tendsto_nhdsWithin f.bij.mapsTo)⟩

lemma Parade.twirl (h : Parade c U π A t) {F : ι → ℂ → ℂ}
    (f : ∀ i, ShortCalibration (F i)) (fix : ∀ i j, F i (corner j) = corner j) :
    Parade c U π A (fun i => t i ∘ F i) := by
  refine ⟨⟨fun i => (h.good i).twirl (f i) (fix i), ?_,
    fun i => (h.maps i).comp (f i).maps, ?_, ?_⟩, h.cut, h.piece, h.finite, h.walls⟩
  · exact fun i => (h.continuous i).comp (fun _ hz =>
      ((f i).signed hz).diff.continuousAt.continuousWithinAt) (f i).bij.mapsTo
  · intro i j ne
    dsimp only [Function.onFun]
    rw [image_comp, image_comp]
    exact (h.apart ne).mono
      (image_mono (f i).maps.image_subset) (image_mono (f j).maps.image_subset)
  · intro x hx
    obtain ⟨i,m⟩ := h.cover hx
    exact ⟨i, by rwa [image_comp, (f i).bij.image_eq]⟩

lemma Bindings.fill_twirl (h : Bindings c U π A t M) (p : Edge ι → ℝ → ℝ)
    (d : ∀ e, Dial (p e)) :
    ∃ F : ι → ℂ → ℂ, (∀ i, ShortCalibration (F i)) ∧ (∀ i j, F i (corner j) = corner j) ∧
      let t' i := t i ∘ F i
      Bindings c U π A t' M ∧ ∀ e, EqOn (stroke t' e) (stroke t e ∘ p e) I := by
  choose F f q using fun i => Triangulation.fill (fun j => p (i,j)) (fun j => d (i,j))
  let u i := t i ∘ F i
  have eq (e) : EqOn (stroke u e) (stroke t e ∘ p e) I :=
    fun s hs => congrArg (t e.1) (q _ _ s hs)
  have im (e) : stroke (fun i => t i ∘ F i) e '' J = stroke t e '' J := by
    rw [((eq e).mono Ioo_subset_Icc_self).image_eq, image_comp, (d e).image_open]
  have stays (i j) : F i (corner j) = corner j := by
    simpa [edge_zero, (d (i,j)).zero] using q i j 0 (by simp)
  refine ⟨F, f, stays, ⟨h.toParade.twirl f stays, h.positive, h.rim_eq, ?_, ?_⟩, eq⟩
  · simpa only [im] using h.lip
  · intro e e' ne
    simpa only [im] using h.link ne

lemma Bindings.fill (h : Bindings c U π A t M) (p : Edge ι → ℝ → ℝ)
    (d : ∀ e, Dial (p e)) :
    ∃ t', Bindings c U π A t' M ∧ ∀ e, EqOn (stroke t' e) (stroke t e ∘ p e) I := by
  obtain ⟨F,_,_,b,r⟩ := h.fill_twirl p d
  exact ⟨_,b,r⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation
