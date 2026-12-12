module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.ClosedReflection

/-!
# Reflection on triangle data; total fees and costs

*Arithmetic estimates* §C.8. `Silver`: reflection, ordinary maps.
`ReflectionSplitting`: confirms "total" J over components
(also total holes fee for C.14).

Modules for proofs instead mainly use `Principle`,
a universal statement comparing realizations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
open SurfaceMetric MetricMesh OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal

universe u

section
variable {ι : Type} {X : Type u} [MetricSpace X] [WSpace X] [Space X]

/-- Price `j` is obtained by realizing these oriented triangles (with sewings)
on a closed conformal surface and taking cost there. -/
def Displays (M : Mesh ι) (g : Cloth ι) (f : ι → ℂ → X) (j : ℝ≥0∞) : Prop :=
  ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : IsSurface S)
    (p : ι → ℂ → S) (F : S → X),
    M.Realizes g p ∧ (∀ i, EqOn (F ∘ p i) (f i) patch) ∧ cost F = j

/-- Closed cost J in a triangle presentation. -/
def price (M : Mesh ι) (g : Cloth ι) (f : ι → ℂ → X) : ℝ≥0∞ :=
  Classical.epsilon (Displays M g f)

structure Shines (M : Mesh ι) (g : Cloth ι) (f : ι → ℂ → X) : Prop where
  reverse : M.rev.Closed ∧ M.rev.Fits f
  realizes : Displays M g f (price M g f)
  agrees {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {p : ι → ℂ → S} {F : S → X}
      (hp : M.Realizes g p) (hF : ∀ i, EqOn (F ∘ p i) (f i) patch) :
    CompactSpace S ∧ Hold F ∧ cost F = price M g f
  finite : price M g f ≠ ⊤

  reflection (h : Cloth ι) (hh : Cloth.Smooth h) :
    (price M g f).toReal + (price M.rev h f).toReal = charge g f + charge h f
  odd (h : Cloth ι) (hh : Cloth.Smooth h) :
    (price M g f).toReal - charge g f = -((price M.rev h f).toReal - charge h f)
  invariant (h : Cloth ι) (hh : Cloth.Smooth h) :
    (price M g f).toReal - charge g f = (price M h f).toReal - charge h f

  /-- Invariance under re-pairing matching edges. -/
  repair (N : Mesh ι) (hc : N.Closed) (ori : N.neg = M.neg) (match_ : N.Fits f) :
    price N g f = price M g f

  extension (f' : ι → ℂ → X) (h : ∀ i, EqOn (f' i) (f i) patch) :
    charge g f' = charge g f ∧ price M g f' = price M g f
  price_congr (h : Cloth ι) (hh : Cloth.Smooth h) :
    charge h f = charge g f → price M h f = price M g f
end

/-- Reflection (C.13), ordinary map case. -/
def Silver : Prop :=
  ∀ {ι : Type} [Finite ι]
    {X : Type u} [MetricSpace X] [WSpace X] [Space X]
    [CompleteSpace X] [DiskSpace X] [Nonempty X] [PureSpace X]
    (M : Mesh ι) (f : ι → ℂ → X) {L : ℝ≥0},
    M.Closed → M.Fits f → FaceLip L f →
      ∀ g : Cloth ι, Cloth.Smooth g → Shines M g f

section

/-- An open on a surface: one connected component. -/
def Wing (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S]
    (j : ConnectedComponents S) : TopologicalSpace.Opens S :=
  ⟨ConnectedComponents.mk ⁻¹' {j}, by
    let := ChartedSpace.locallyPathConnectedSpace ℂ S
    exact (isOpen_discrete {j}).preimage ConnectedComponents.continuous_coe⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type}

abbrev Cast (P : ι → Port S) (j : ConnectedComponents S) :=
  {i : ι // ConnectedComponents.mk (P i).center = j}

/-- Read the holes component by component. -/
def PartReads (P : ι → Port S)
    (Q : ∀ j : ConnectedComponents S, Cast P j → Port (Wing S j)) : Prop :=
  ∀ j, Legal (Q j) ∧ ∀ i,
    (Q j i).level = (P i.val).level ∧
    EqOn (Subtype.val ∘ (Q j i).tile) (P i.val).tile (closedBall 0 (P i.val).radius)

/-- Backing disconnected uses of fee / cost. In particular:
* Members of the family are closed and connected; there's a restriction of holes.
* For every such, fee is literally the sum. (Also with no holes in some components.)
* Same for cost.
-/
structure Breaks (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S]
    (X : Type u) [MetricSpace X] [WSpace X] [Space X] : Prop where
  finite : Finite (ConnectedComponents S)
  fields (j : ConnectedComponents S) :
    IsSurface (Wing S j) ∧ CompactSpace (Wing S j) ∧ ConnectedSpace (Wing S j) ∧
    Hol (fun x : Wing S j => x.1)
  costs (f : S → X) (hf : Hold f) :
    (∀ j, Hold (fun x : Wing S j => f x)) ∧
      cost f = ∑' j, cost (fun x : Wing S j => f x)
  fees {ι : Type} [Finite ι] (P : ι → Port S) (h : Legal P) :
    (∃ Q, PartReads P Q) ∧
    (∀ i, (P i).disk ⊆ connectedComponent (P i).center) ∧
    (∀ j, Finite (Cast P j)) ∧
    (∀ Q, PartReads P Q → ∀ a : ι → X,
      fee P a = ∑' j, fee (Q j) (fun i => a i.val))
  empty {ι : Type} [IsEmpty ι] (P : ι → Port S) (a : ι → X) : fee P a = 0

end

def ReflectionSplitting : Prop :=
  ∀ {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {X : Type u} [MetricSpace X] [WSpace X] [Space X]
    [CompleteSpace X] [DiskSpace X] [Nonempty X] [PureSpace X], Breaks S X

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
