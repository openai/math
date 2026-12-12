module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.DifferentialData
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.PointedLimit
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-!
# Lower semicontinuity and strong convergence: specification

*Arithmetic estimates* §C.7 and §C.9. A regional version (an open, or a face
including its boundary), with finite sums (for multi-face surfaces;
we only need to talk about the faces here).

We formulate convergence quite simply, just requiring distances converging
within each face. This works equally for ordinary uniform convergence,
the developing maps on each face for flat bundles, and maps into varying
spaces with ultralimit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
open OAI.NumberTheory.Transcendence.Schanuel.CAT

section

variable {A : Type}

/-- Energy on a piece (finite sum). -/
def total (s : Set ℂ) (g : A → ℂ → Op) {X : Type*} [MetricSpace X] (f : A → ℂ → X) : ℝ :=
  ∑' a, energy (g a) (f a) s

open scoped InnerProductSpace in
/-- Weak-star convergence of forms (test each coefficient against L¹). -/
def WeakStar {J : Type*} (l : Filter J) (s : Set ℂ) (q : J → ℂ → Op) (Q : ℂ → Op) : Prop :=
  ∀ v w : ℂ, ∀ φ : ℂ → ℝ, IntegrableOn φ s →
    Tendsto (fun j => ∫ z in s, φ z * ⟪q j z v, w⟫_ℝ) l
      (𝓝 (∫ z in s, φ z * ⟪Q z v, w⟫_ℝ))

/-- Admissible *test* coframe on a region. -/
structure Test (g : ℂ → Op) (s : Set ℂ) : Prop where
  measurable : AEMeasurable g (volume.restrict s)
  pos : ∀ᵐ z ∂volume.restrict s, 0 < (g z).det
  integrable : IntegrableOn (fun z => ‖g z‖ ^ 2 / (g z).det) s

variable {J X : Type*} [MetricSpace X] {Y : J → Type*} [∀ j, MetricSpace (Y j)]

/-- Pointwise two-point convergence within each face, uniform Lipschitz bound. -/
structure Approach (l : Filter J) (L : ℝ≥0) (s : Set ℂ)
    (u : ∀ j, A → ℂ → Y j) (f : A → ℂ → X) : Prop where
  bound : ∀ᶠ j in l, ∀ a, LipschitzOnWith L (u j a) s
  distances : ∀ a, ∀ z ∈ s, ∀ w ∈ s, Tendsto (fun j => dist (u j a z) (u j a w))
    l (𝓝 (dist (f a z) (f a w)))

/-- LSC on regions including possibly noncompact. -/
structure RegionalConsequences (l : Filter J) (s : Set ℂ) (u : ∀ j, ℂ → Y j)
    (f : ℂ → X) : Prop where
  lip : LocallyLipschitzOn s f
  energy {g : ℂ → Op} (hg : Frame g s) :
    (∫⁻ z in s, ENNReal.ofReal (dirichlet g f z)) ≤
      liminf (fun j => ∫⁻ z in s, ENNReal.ofReal (dirichlet g (u j) z)) l
  directional (v : ℂ) {t : Set ℂ} (ht : MeasurableSet t) (hts : t ⊆ s) :
    (∫⁻ z in t, ENNReal.ofReal (quad (qField f z) v)) ≤
      liminf (fun j => ∫⁻ z in t, ENNReal.ofReal (quad (qField (u j) z) v)) l

structure LowerConsequences (l : Filter J) (L : ℝ≥0) (s : Set ℂ) (g : A → ℂ → Op)
    (u : ∀ j, A → ℂ → Y j) (f : A → ℂ → X) : Prop where
  lip : ∀ a, LipschitzOnWith L (f a) s
  lsc : ∀ r < total s g f, ∀ᶠ j in l, r < total s g (u j)
  dominates (a : A) (Q : ℂ → Op)
      (hQ : AEMeasurable Q (volume.restrict s))
      (hb : ∃ C : ℝ, ∀ᵐ z ∂volume.restrict s, ‖Q z‖ ≤ C)
      (h : WeakStar l s (fun j => qField (u j a)) Q) :
    ∀ᵐ z ∂volume.restrict s, ∀ v, quad (qField (f a) z) v ≤ quad (Q z) v

/-- Given total energy convergence, we have convergence everywhere
(in the sense of integrals, not pointwise). -/
structure StrongConsequences (l : Filter J) (s : Set ℂ)
    (u : ∀ j, A → ℂ → Y j) (f : A → ℂ → X) : Prop where
  weakStar (a : A) : WeakStar l s (fun j => qField (u j a)) (qField (f a))
  eq (a : A) (Q : ℂ → Op) (hQ : AEMeasurable Q (volume.restrict s))
      (hb : ∃ C : ℝ, ∀ᵐ z ∂volume.restrict s, ‖Q z‖ ≤ C)
      (h : WeakStar l s (fun j => qField (u j a)) Q) :
    qField (f a) =ᵐ[volume.restrict s] Q
  test_face (a : A) {t : Set ℂ} (ht : MeasurableSet t) (hts : t ⊆ s)
      {k : ℂ → Op} (hk : Test k t) :
    Tendsto (fun j => energy k (u j a) t) l (𝓝 (energy k (f a) t))
  test (t : A → Set ℂ) (ht : ∀ a, MeasurableSet (t a)) (hts : ∀ a, t a ⊆ s)
      (k : A → ℂ → Op) (hk : ∀ a, Test (k a) (t a)) :
    Tendsto (fun j => ∑' a, energy (k a) (u j a) (t a))
      l (𝓝 (∑' a, energy (k a) (f a) (t a)))

end

structure Lower.{u,v,w} : Prop where
  ultra {J : Type u} (U : Ultrafilter J) {Y : J → Type w} [∀ j, MetricSpace (Y j)]
      [∀ j, Space (Y j)] (o : ∀ j, Y j) : Space (UL U o)
  region {J : Type u} {l : Filter J} [l.NeBot] {X : Type v} [MetricSpace X] [Space X]
      {Y : J → Type w} [∀ j, MetricSpace (Y j)] [∀ j, Space (Y j)]
      {s : Set ℂ} (hs : MeasurableSet s) (hs' : s =ᵐ[volume] interior s)
      {u : ∀ j, ℂ → Y j} {f : ℂ → X}
      (hu₀ : ∀ᶠ j in l, LocallyLipschitzOn s (u j))
      (hu : ∀ z ∈ s, ∃ t ∈ 𝓝[s] z, ∃ L, ∀ᶠ j in l, LipschitzOnWith L (u j) t)
      (h : ∀ z ∈ s, ∀ w ∈ s, Tendsto (fun j => dist (u j z) (u j w)) l (𝓝 (dist (f z) (f w)))) :
    RegionalConsequences l s u f
  consequences {J : Type u} {l : Filter J} [l.NeBot] {X : Type v} [MetricSpace X] [Space X]
      {Y : J → Type w} [∀ j, MetricSpace (Y j)] [∀ j, Space (Y j)]
      {A : Type} [Finite A] {s : Set ℂ} (hs : IsCompact s)
      (hs' : s =ᵐ[volume] interior s)
      {g : A → ℂ → Op} (hg : ∀ a, Frame (g a) s)
      {u : ∀ j, A → ℂ → Y j} {f : A → ℂ → X} {L : ℝ≥0} (h : Approach l L s u f) :
    LowerConsequences l L s g u f ∧
      (Tendsto (fun j => total s g (u j)) l (𝓝 (total s g f)) →
          StrongConsequences l s u f)
  measurable {X : Type v} [MetricSpace X] [Space X]
      {s : Set ℂ} (hs : MeasurableSet s) (hs' : s =ᵐ[volume] interior s)
      {f : ℂ → X} (hf : LocallyLipschitzOn s f) :
    AEMeasurable (qField f) (volume.restrict s) ∧
      (∀ {L : ℝ≥0}, LipschitzOnWith L f s →
        ∀ᵐ z ∂volume.restrict s, ‖qField f z‖ ≤ (L : ℝ)^2) ∧
      ∀ g : ℂ → Op, Frame g s → AEMeasurable (dirichlet g f) (volume.restrict s)
  pairing {s : Set ℂ} {q : ℂ → Op} (hq : AEMeasurable q (volume.restrict s))
      {C : ℝ} (hb : ∀ᵐ z ∂volume.restrict s, ‖q z‖ ≤ C)
      (v w : ℂ) {φ : ℂ → ℝ} (hφ : IntegrableOn φ s) :
    IntegrableOn (fun z => φ z * inner ℝ (q z v) w) s
  test {s : Set ℂ} (hs : IsCompact s) {g : ℂ → Op} (hg : Frame g s) : Test g s
  integrable {X : Type v} [MetricSpace X] [Space X]
      {s : Set ℂ} (hs : IsCompact s) (hs' : s =ᵐ[volume] interior s)
      {f : ℂ → X} {L : ℝ≥0} (hf : LipschitzOnWith L f s)
      {t : Set ℂ} (ht : MeasurableSet t) (hts : t ⊆ s)
      {g : ℂ → Op} (hg : Test g t) :
    IntegrableOn (dirichlet g f) t

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity
