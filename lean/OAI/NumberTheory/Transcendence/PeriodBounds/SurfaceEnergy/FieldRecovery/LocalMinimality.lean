module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.LocalComparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.FiniteMonodromy

/-!
# Symmetric comparison and local minimality for fields

Statements for *Arithmetic estimates*, §C.9. Finite monodromy presented as in
`Bounty`. All the hypotheses, costs and integrals downstairs.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

open MetricMesh CoverCosts

universe u

section Definitions
variable {S U : Type} {X : Type u} [MetricSpace X] [Space X]

def turn (d : S → ℝ) (t : S → I) : S → ℝ :=
  fun x => (1 - 2 * (t x : ℝ)) * d x

/-- Closure and existence assertions. -/
structure InterpolationData (q : U → S) (L : (U → X) → Prop)
    (Lr : (S → ℝ) → Prop) (Lt : (S → I) → Prop) : Prop where
  distance {f g} (hf : L f) (hg : L g) : ∃ d, d ∘ q = gap f g
  regular {f g} (hf : L f) (hg : L g) {d} (hd : d ∘ q = gap f g) :
    Lr d
  interpolate {f g} (hf : L f) (hg : L g) {d} (hd : d ∘ q = gap f g)
      {t} (ht : Lt t) :
    L (meet f g (t ∘ q)) ∧ Lr (turn d t)
  rotate {θ} (hl : Lr θ) : Lt (swivel θ)

/-- The comparison assertions; K is where t must vanish. -/
structure PairComparison (q : U → S) (L : (U → X) → Prop)
    (Lr : (S → ℝ) → Prop) (Lt : (S → I) → Prop)
    (J J' : (U → X) → ℝ) (E : (S → ℝ) → ℝ)
    (spin : (S → ℝ) → (S → ℝ) → ℝ) (K : Set S) : Prop
    extends InterpolationData q L Lr Lt where
  pair {f g} (hf : L f) (hg : L g) {d} (hd : d ∘ q = gap f g)
      {t} (ht : Lt t) (hz : ∀ x ∈ K, t x = 0) :
    J (meet f g (t ∘ q)) - J f + (J' (meet g f (t ∘ q)) - J' g) ≤
      (E (turn d t) - E d) / 2
  cut {f g} (hf : L f) (hg : L g) {d} (hd : d ∘ q = gap f g)
      {θ} (hl : Lr θ) (hz : ∀ x ∈ K, swivel θ x = 0) :
    J (meet f g (swivel θ ∘ q)) - J f + (J' (meet g f (swivel θ ∘ q)) - J' g) ≤ spin d θ

variable [TopologicalSpace U] [TopologicalSpace S]
  [ChartedSpace ℂ U] [ChartedSpace ℂ S] [WSpace X]

def Edit (q : U → S) (f g : U → X) : Prop :=
  ∃ A K, IsOpen A ∧ IsCompact K ∧ K ⊆ A ∧
    WeakHarmonic f (q ⁻¹' A) ∧ EqOn g f (q ⁻¹' Kᶜ)

variable {q : U → S} (ρ : deck q →* (X ≃ᵢ X))

def roles (L : (U → X) → Prop) (f : U → X) : Prop :=
  Equivariant ρ f ∧ L f

def entry (f : U → X) : ℝ :=
  (bounty ρ f).toReal

/-- Both assertions on closed surfaces. -/
structure FieldMinimality (L : (U → X) → Prop)
    (Lr : (S → ℝ) → Prop) (Lt : (S → I) → Prop)
    (E : (S → ℝ) → ℝ) (spin : (S → ℝ) → (S → ℝ) → ℝ) : Prop where
  octave : PairComparison q (roles ρ L) Lr Lt (entry ρ) (entry ρ) E spin ∅
  finite {f} (hf : roles ρ L f) : Hold f ∧ bounty ρ f ≠ ⊤
  minimal {f g} (hf : roles ρ L f) (hg : roles ρ L g)
      {d} (hd : d ∘ q = gap f g) (he : Edit q f g) :
    E d ≤ entry ρ g - entry ρ f

end Definitions

class Band : Prop where
  smooth
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      [MeasurableSpace S] [BorelSpace S]
      {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      {q : U → S}
      {ρ : deck q →* (X ≃ᵢ X)} (h : RegularMonodromy ρ) :
    FieldMinimality ρ Lip Lip Lip (fun d => (power d).real univ) smoothSpin

  triangle
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      {q : U → S}
      {ρ : deck q →* (X ≃ᵢ X)} (h : RegularMonodromy ρ)
      {ι : Type} [Finite ι] {M : Mesh ι} {g : Cloth ι}
      {p : ι → ℂ → S} {ℓ : ι → ℂ → U}
      (hp : M.Realizes g p) (hl : Lifts p q ℓ) :
    FieldMinimality ρ (PiecewiseLip ℓ) (PiecewiseLip p) (PiecewiseLip p)
      (fun d => MeshGluing.charge g (rows p d)) (piecewiseTwist g p)

  holder
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      {q : U → S}
      {ρ : deck q →* (X ≃ᵢ X)} (h : RegularMonodromy ρ)
      {f g : U → X} (hf : roles ρ Hold f) (hg : roles ρ Hold g)
      (he : Edit q f g) :
    bounty ρ f ≤ bounty ρ g

  piece
      {S : Type} [TopologicalSpace S] [T2Space S]
      {U : Type} [TopologicalSpace U]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      {q : U → S} (hq : Reg q)
      {ρ : deck q →* (X ≃ᵢ X)} (hs : Finite ρ.range)
      {ι : Type} [Finite ι] {M : Mesh ι} {g : Cloth ι}
      {p : ι → ℂ → S} {ℓ : ι → ℂ → U}
      (hp : M.Presents p) (hg : Cloth.Smooth g) (hl : Lifts p q ℓ)
      {B C : Form X} (hB : B.Valid) (hC : C.Valid)
      (hb : ∀ γ, B.MapsTo B (ρ γ)) (hc : ∀ γ, C.MapsTo C (ρ γ)) :
    PairComparison q (roles ρ (PiecewiseLip ℓ)) (PiecewiseLip p) (PiecewiseLip p)
      (fun f => B.meshJ M g (rows ℓ f)) (fun f => C.meshJ M g (rows ℓ f))
      (fun d => MeshGluing.charge g (rows p d)) (piecewiseTwist g p) (seam p M.rim)

/-! ## Calibration and totals -/

structure LocalFieldLaws : Prop where
  /-- Dirichlet measure for the smooth case. -/
  watts
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      [MeasurableSpace S] [BorelSpace S]
      {f : S → ℝ} (hf : Lip f) :
    HasPaste (dirichlet 1) id f (power f) ∧ IsFiniteMeasure (power f)

section

variable {ι : Type} [Finite ι]

/-- Adding up C2 over a finite family. -/
lemma add_pair (a b c d e f : ι → ℝ)
    (h : ∀ i, a i - b i + (c i - d i) ≤ (e i - f i) / 2) :
    ((∑' i, a i) - ∑' i, b i) + ((∑' i, c i) - ∑' i, d i) ≤
      ((∑' i, e i) - ∑' i, f i) / 2 := by
  let := Fintype.ofFinite ι
  simp only [tsum_fintype, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_le_sum
  exact fun i _ => h i

/-- Adding up C3. -/
lemma add_cut (a b c d e : ι → ℝ)
    (h : ∀ i, a i - b i + (c i - d i) ≤ e i) :
    ((∑' i, a i) - ∑' i, b i) + ((∑' i, c i) - ∑' i, d i) ≤ ∑' i, e i := by
  let := Fintype.ofFinite ι
  simp only [tsum_fintype, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  exact fun i _ => h i

/-- Adding up minimality. -/
lemma add_minimal (a b c : ι → ℝ) (h : ∀ i, a i ≤ b i - c i) :
    (∑' i, a i) ≤ (∑' i, b i) - ∑' i, c i := by
  let := Fintype.ofFinite ι
  simp only [tsum_fintype, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  exact fun i _ => h i

end

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
