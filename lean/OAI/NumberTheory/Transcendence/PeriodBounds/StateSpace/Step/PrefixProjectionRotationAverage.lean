module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.PrefixProjection
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.PrefixProjectionSpin
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.RotationAverage
public import OAI.NumberTheory.Transcendence.PeriodBounds.Reynolds.Orbit
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Averaging

Generalize finite case Reynolds.Orbit (adapted).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Rotor

open Matrix MeasureTheory SurfaceEnergy

-- As OAI.NumberTheory.Transcendence.TensorRate/Rates/Rotate etc.
open scoped Matrix.Norms.L2Operator in
lemma compact (R : Type) [RCLike R] (κ : Type) [Fintype κ] [DecidableEq κ] [Nonempty κ] :
    CompactSpace (unitaryGroup κ R) := by
  apply isCompact_iff_compactSpace.mp
  have : ProperSpace (Matrix κ κ R) := FiniteDimensional.proper R _
  apply (isCompact_closedBall 0 1).of_isClosed_subset isClosed_unitary
  intro g hg
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (CStarRing.norm_of_mem_unitary hg).le

variable {G X : Type*} [Group G] [TopologicalSpace G] [MetricSpace X]
    [Space X] [CompleteSpace X] {s : Set X} {x : X} {f : G → X}

structure Shines (s : Set X) (x : X) (f : G → X) : Prop where
  lantern : FourierArray s x f
  projects : Projects s x (project s x)

lemma Shines.mem (h : Shines s x f) {t : Set X} (hc : IsClosed t) (hg : Geoconvex t)
    (hm : ∀ g, f g ∈ t) : project s x ∈ t := by
  let := borel G
  obtain ⟨μ,haar,prob⟩ := h.lantern.2.2.1
  obtain ⟨_,l,e⟩ := h.lantern.2.2.2 μ
  exact e ▸ l.bary_mem hc hg (ae_of_all _ hm)

omit [TopologicalSpace G] in
lemma projects [MeasurableSpace G] [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant]
    [IsProbabilityMeasure μ]
    (T : G → X → X) (i : ∀ g, Isometry (T g)) (k : ∀ g h x, T (g*h) x = T g (T h x))
    (x : X) (l : IsL1 μ (fun g => T g x)) :
    Projects {y | ∀ g, T g y = y} x (bary μ (fun g => T g x)) := by
  have hm (g) : T g (bary μ (fun h => T h x)) = bary μ (fun h => T h x) := by
    rw [l.isometry_bary (i g)]
    simp only [Function.comp_def, ← k]
    exact l.bary_comp (measurePreserving_mul_left _ g)
  have hd (y : X) (hy : ∀ g, T g y = y) (g) : dist (T g x) y = dist x y := by
    simpa only [hy] using (i g).dist_eq x y
  refine ⟨hm, fun y hy => ?_⟩
  have h := l.variance y
  simp [hd y hy, hd _ hm] at h
  linarith only [h]

open TopologicalSpace in
lemma shines [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    (T : G → X → X) (i : ∀ g, Isometry (T g)) (k : ∀ g h x, T (g*h) x = T g (T h x))
    (x : X) (c : Continuous (fun g => T g x)) :
    Shines {y | ∀ g, T g y = y} x (fun g => T g x) := by
  borelize G
  have l (μ : Measure G) [IsProbabilityMeasure μ] : IsL1 μ (fun g => T g x) :=
    ⟨c.aestronglyMeasurable, fun y =>
     (c.dist continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)⟩
  -- Haar normalization as elsewhere e.g. Arith.Often
  let ν : Measure G := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure ν := ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩
  have e := projects ν T i k x (l ν)
  exact
    { lantern := ⟨inferInstance, c, ⟨ν, inferInstance, this⟩, fun μ _ _ =>
        ⟨fun y => ((c.dist continuous_const).pow 2).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _),
         l μ, Reynolds.eq_project (projects μ T i k x (l μ))⟩⟩
      projects := Reynolds.eq_project e ▸ e }

variable [ActionFacts] [FoldFacts]
variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Fintype ι] [DecidableEq ι]

open scoped Matrix.Norms.L2Operator in
lemma Mixer.Valid.shines {R : Type} [RCLike R] {m : Mixer R ι}
    (h : m.Valid) (x : StateSpace A t ι) (n : ℕ) :
    Shines (fixedSet m.lights n) x
      (fun g : unitaryGroup (StateBlocks n) R => spin 0 n (m.mix g.val) x) := by
  let T (g : unitaryGroup (StateBlocks n) R) (x : StateSpace A t ι) := spin 0 n (m.mix g.val) x
  have a : fixedSet m.lights n = {y | ∀ g, T g y = y} := by
    ext
    refine ⟨fun hy g => hy _ ⟨_,g.prop.1,rfl⟩, ?_⟩
    rintro hy _ ⟨g,hg,rfl⟩
    exact hy ⟨_,mem_unitaryGroup_iff'.mpr hg⟩
  rw [a]
  have := compact R (StateBlocks n)
  refine Rotor.shines T (fun g => isometry_spin _ (m.good g.prop.1)) (fun g k y => ?_) x ?_
  · simp only [T]
    change spin 0 n (m.mix (g.val * k.val)) y = _
    rw [h.mul, spin_mul _ (m.good g.prop.1) (m.good k.prop.1)]
  · exact continuous_iff_continuousAt.mpr fun g =>
      (continuousAt_spin 0 x (m.good g.prop.1)).comp
        (x := g) (f := fun g : unitaryGroup (StateBlocks n) R => m.mix g.val)
        (h.continuous.comp continuous_subtype_val).continuousAt

lemma ray_projects {r : Lights ι} (hr : NaturalPrefixActions r) (n : ℕ) (x : StateSpace A t ι) :
    Projects (fixedSet r n) x (project (fixedSet r n) x) := by
  obtain ⟨_,_,_,h,rfl⟩ := lights_valid hr
  exact (h.shines x n).projects

lemma ray_transfer {r : Lights ι} (hr : NaturalPrefixActions r)
    {n : ℕ} {x : StateSpace A t ι} {s : Set (StateSpace A t ι)} (hc : IsClosed s) (hg : Geoconvex s)
    (hs : ∀ g ∈ r n, spin 0 n g x ∈ s) :
    project (fixedSet r n) x ∈ s := by
  obtain ⟨_,_,_,h,rfl⟩ := lights_valid hr
  exact (h.shines x n).mem hc hg fun g => hs _ ⟨_,g.prop.1,rfl⟩

end Rotor

theorem ProjectionAverages.of_prerequisites [ActionFacts] [FoldFacts] : ProjectionAverages where
  real := by
    intro _ A _ _ t ι _ x n
    classical
    let := Fintype.ofFinite ι
    exact ((Rotor.realm_valid ι).shines x n).lantern
  complex := by
    intro _ A _ _ t ι _ x n
    classical
    let := Fintype.ofFinite ι
    exact ((Rotor.dream_valid ι).shines x n).lantern

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
