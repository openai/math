module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.FiniteMonodromy
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.ClosedConvexity
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.ClosedReflection

/-!
# Closed costs, especially finite monodromy

*Arithmetic estimates* §C. Orientation reversal, cost densities, inequalities for fields.
As in SurfaceMetric, one field on a connected surface via representation of the
deck group of a regular cover. Componentwise convention for a finite
family of these. Lipschitz via triangle branches (or smoothly), Hölder
smoothly.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts
open SurfaceMetric MetricMesh OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal

open MeshCosts MeshGluing
open scoped unitInterval
universe u

/-! ## Density pins for fields (also nonclosed) -/

def branchFace {U ι : Type} {X : Type u} (f : U → X) (ℓ : ι → ℂ → U) : ι → ℂ → X :=
  fun i => f ∘ ℓ i

/-- Density agreement almost everywhere on lifted faces. -/
structure Flows {U S ι : Type} [TopologicalSpace U]
    (p : ι → ℂ → S) (q : U → S) (ℓ : ι → ℂ → U)
    {X : Type u} [MetricSpace X] (f : U → X) (B : Form X) : Prop where
  density (i) {D : Set ℂ} (hd : IsOpen D) (hd' : D ⊆ patch)
      {k : ℂ → U} (hk : ContinuousOn k D) (he : EqOn (q ∘ k) (p i) D) :
    ∀ᵐ z ∂volume.restrict D,
      B.beta (f ∘ k) z = B.beta (branchFace f ℓ i) z ∧
      ∀ g : ℂ → Op, dirichlet g (f ∘ k) z = dirichlet g (branchFace f ℓ i) z
  lifts {l : ι → ℂ → U} (hl : Lifts p q l) :
      (∀ i, ∀ᵐ z ∂volume.restrict patch,
        B.beta (branchFace f l i) z = B.beta (branchFace f ℓ i) z ∧
        ∀ g : ℂ → Op,
          dirichlet g (branchFace f l i) z = dirichlet g (branchFace f ℓ i) z) ∧
      ∀ M : Mesh ι, ∀ g : Cloth ι,
        signed B M (branchFace f l) = signed B M (branchFace f ℓ) ∧
        B.meshJ M g (branchFace f l) = B.meshJ M g (branchFace f ℓ) ∧
        charge g (branchFace f l) = charge g (branchFace f ℓ)

structure Pool : Prop where
  flows {U S ι : Type} [TopologicalSpace U] [TopologicalSpace S]
      {p : ι → ℂ → S} {q : U → S} {ℓ : ι → ℂ → U}
      {X : Type u} [MetricSpace X]
      {ρ : deck q →* (X ≃ᵢ X)} {f : U → X} {B : Form X}
      (hq : Reg q) (hl : Lifts p q ℓ) (hf : Equivariant ρ f)
      {L : ℝ≥0} (hlip : FaceLip L (branchFace f ℓ))
      (hb : B.Local) (hi : ∀ γ, B.MapsTo B (ρ γ)) :
    Flows p q ℓ f B

/-! ## Reflection & primitive agreement -/

section
variable {S U ι : Type} [TopologicalSpace S] [TopologicalSpace U]
    {q : U → S}
    {X : Type u} [MetricSpace X] [WSpace X] [Space X]

def Minted (M : Mesh ι) (g : Cloth ι) (p : ι → ℂ → S)
    (ρ : deck q →* (X ≃ᵢ X)) (f : U → X) (j : ℝ≥0∞) : Prop :=
  ∃ (_ : ChartedSpace ℂ S) (_ : ChartedSpace ℂ U)
    (_ : IsSurface S) (_ : IsSurface U) (_ : CompactSpace S),
    M.Realizes g p ∧ RegularMonodromy ρ ∧ bounty ρ f = j

/-- Price including its energy and signed contribution. -/
structure Marks (j : ℝ≥0∞) (a b : ℝ) : Prop where
  finite : j ≠ ⊤
  identity : j.toReal = a + b

structure Echoes (M : Mesh ι) (p : ι → ℂ → S) (ℓ : ι → ℂ → U)
    (ρ : deck q →* (X ≃ᵢ X)) (f : U → X) : Prop where
  reverse : M.rev.Closed ∧ M.rev.Presents p
  realized (g : Cloth ι) (hg : Cloth.Smooth g) : ∃ j, Minted M g p ρ f j
  unique {g j j'} : Minted M g p ρ f j → Minted M g p ρ f j' → j = j'
  density {g j} (h : Minted M g p ρ f j)
      {B : Form X} (hb : B.Valid) (hi : ∀ γ, B.MapsTo B (ρ γ)) :
    Marks j (charge g (branchFace f ℓ)) (signed B M (branchFace f ℓ))
  /-- Reflection (allowed changes: metric, reversing, realization). -/
  mirror {N g h j k} (hc : N = M.rev ∨ N = M)
      (hj : Minted M g p ρ f j) (hk : Minted N h p ρ f k) :
    Mirror j k (charge g (branchFace f ℓ)) (charge h (branchFace f ℓ))
      (N = M.rev) (N = M)

end

structure CoverIndependence : Prop where
  invariant {S U : Type} [TopologicalSpace U] {q : U → S}
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [Nonempty X] [PureSpace X]
      {ρ : deck q →* (X ≃ᵢ X)}
      (hw : ∀ γ, WMap (ρ γ)) (hfin : Finite ρ.range) :
    ∃ B : Form X, B.Valid ∧ ∀ γ, B.MapsTo B (ρ γ)
  reflection
      {S : Type} [TopologicalSpace S] [T2Space S]
      {U : Type} [TopologicalSpace U] {q : U → S}
      {ι : Type} [Finite ι]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [Nonempty X] [PureSpace X]
      {M : Mesh ι} {p : ι → ℂ → S} {ℓ : ι → ℂ → U}
      {ρ : deck q →* (X ≃ᵢ X)}
      {f : U → X} {L : ℝ≥0}
      (hc : M.Closed) (hp : M.Presents p) (hq : Reg q) (hl : Lifts p q ℓ)
      (hw : ∀ γ, WMap (ρ γ)) (hfin : Finite ρ.range)
      (hf : Equivariant ρ f) (hlip : FaceLip L (branchFace f ℓ)) :
    Echoes M p ℓ ρ f
  /-- Also literal upstairs version: divide in MeshGluing. -/
  upstairs {ι : Type} [Finite ι]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [Nonempty X] [PureSpace X]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T] [CompactSpace T]
      {M N : Mesh ι} {g h : Cloth ι} {p : ι → ℂ → S} {q : ι → ℂ → T}
      {f : ι → ℂ → X} {L : ℝ≥0} {F : S → X} {G : T → X}
      (hp : M.Realizes g p) (hq : N.Realizes h q)
      (hf : FaceLip L f)
      (hF : ∀ i, EqOn (F ∘ p i) (f i) patch)
      (hG : ∀ i, EqOn (G ∘ q i) (f i) patch)
      (d : ℕ) (hd : 0 < d) :
    Mirror (cost F / d) (cost G / d) (charge g f / d) (charge h f / d)
      (N.neg = M.rev.neg) (N.neg = M.neg) ∧
    (∀ (B : Form X), B.Valid →
      Marks (cost F / d) (charge g (fun i => F ∘ p i) / d)
        (signed B M (fun i => F ∘ p i) / d))

/-! ## Convexity and submean on closed surfaces -/

section
variable {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U]
  {X : Type u} [MetricSpace X]

/-- Family uniformly locally Lipschitz in surface variable. -/
def DiskVariation (D : Set ℂ) (F : ℂ → U → X) : Prop :=
  ∀ t : Tile U, ∀ w ∈ t.source,
    ∃ L : ℝ≥0, ∃ V ∈ 𝓝 w, ∀ z ∈ D, LipschitzOnWith L (F z ∘ t) V

variable [WSpace X]

/-- Submean using smooth uniform Lipschitz. -/
def SubmeanOnDisks (good : (U → X) → Prop) (J : (U → X) → ℝ≥0∞) : Prop :=
  ∀ o : ℂ, ∀ r : ℝ, 0 < r → ∀ F : ℂ → U → X,
    (∀ x, WHolo (F · x) (closedBall o r)) →
    DiskVariation (closedBall o r) F →
    (∀ z ∈ closedBall o r, good (F z)) →
    SubmeanAt o r (fun z => J (F z)) ∧
    ∀ z ∈ closedBall o r, Lip (F z)

variable [Space X]

structure EquivariantSubmean {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {q : U → S} (ρ : deck q →* (X ≃ᵢ X)) : Prop where
  convex : HasConvexity (fun f => Equivariant ρ f ∧ Hold f) (bounty ρ)
  mesh {ι : Type} [Finite ι] {M : Mesh ι} {g : Cloth ι} {p : ι → ℂ → S}
      {ℓ : ι → ℂ → U}
      (hp : M.Realizes g p) (hl : Lifts p q ℓ) (L : ℝ≥0) :
    HasSubmean (fun f => Equivariant ρ f ∧ FaceLip L (branchFace f ℓ)) (bounty ρ)
  smooth : SubmeanOnDisks (Equivariant ρ) (bounty ρ)

end

structure SmoothSubmean : Prop where
  /-- Smooth version of `ClosedConvexity` submean. -/
  ordinary
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [Nonempty X] [PureSpace X] :
    SubmeanOnDisks (fun _ : S → X => True) cost ∧
      ∀ d : ℕ, 0 < d → SubmeanOnDisks (fun _ : S → X => True) (fun f => cost f / d)
  /-- Version of both assertions for finite monodromy. -/
  finite
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U] {q : U → S}
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [Nonempty X] [PureSpace X]
      {ρ : deck q →* (X ≃ᵢ X)}
      (h : RegularMonodromy ρ) :
    EquivariantSubmean ρ

/-! ## The finite-family totals -/

structure Archipelago : Prop where
  marks {ι : Type} [Finite ι]
      {j : ι → ℝ≥0∞} {a b : ι → ℝ}
      (h : ∀ i, Marks (j i) (a i) (b i)) :
    Marks (∑' i, j i) (∑' i, a i) (∑' i, b i)
  mirror {ι : Type} [Finite ι]
      {j k : ι → ℝ≥0∞} {a b : ι → ℝ}
      {rev same : ι → Prop}
      (h : ∀ i, Mirror (j i) (k i) (a i) (b i) (rev i) (same i)) :
    Mirror (∑' i, j i) (∑' i, k i) (∑' i, a i) (∑' i, b i)
      (∀ i, rev i) (∀ i, same i)
  convex {ι : Type} [Finite ι] {j : ι → I → ℝ≥0∞}
      (h : ∀ i, ConvexCurve (j i)) :
    ConvexCurve (fun t => ∑' i, j i t)
  mean {ι : Type} [Finite ι] {j : ι → ℂ → ℝ≥0∞}
      {o : ℂ} {r : ℝ} (hr : 0 < r)
      (h : ∀ i, SubmeanAt o r (j i)) :
    SubmeanAt o r (fun z => ∑' i, j i z)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts
