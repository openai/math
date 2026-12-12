module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.SmoothMetrics
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.Dissections

/-!
# Calibration and cut transfer

*Arithmetic estimates* §C7 (6518), smooth triangulation.
For moving from a smooth piece to smaller pieces, comparing smooth triangulations.
*Arithmetic estimates* L6518 and §C.8 onwards (especially additivity under cuts).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation

open Filter Set MetricMesh Topology
open scoped ContDiff

open scoped NNReal

variable {S T T' : Type} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace T']
variable {ι κ : Type}

/-- Canonical projection between pieces when one open region is contained in the other. -/
structure Projects (π : T → S) (π' : T' → S) (f : T' → T) : Prop where
  continuous : Continuous f
  eq : π ∘ f = π'

/-- Pinning the topology of our smooth pieces.

In `branches`:
* choose `V t` any desired neighborhoods of the points lying above `z`;
* for sufficiently small open neighborhoods `N` of `z`,
  a bijection between the fiber and the components of `N ∩ U` approaching `z`;
* the closure of the corresponding component upstairs is a neighborhood
  fitting inside the desired neighborhood.
-/
structure BranchInfo (U : Set S) (π : T → S) : Prop where
  projects {V} (s : V ⊆ U) {T' : Type} [TopologicalSpace T'] {π' : T' → S} (p : Piece V π') :
    ∃! f, Projects π π' f
  unique {T' : Type} [TopologicalSpace T'] {π' : T' → S} (p : Piece U π') :
    ∃ f : T' ≃ₜ T, Projects π π' f
  core : IsOpenEmbedding ((π ⁻¹' U).domRestrict π)
  range : Set.range π = closure U
  branches (z : S) (V : T → Set T) (hv : ∀ t, π t = z → V t ∈ 𝓝 t) :
    ∃ W ∈ 𝓝 z, ∀ N, IsOpen N → z ∈ N → N ⊆ W →
      let approaches (C : Set S) :=
        (∃ y ∈ N ∩ U, connectedComponentIn (N ∩ U) y = C) ∧ z ∈ closure C
      let B (C : Set S) := closure (π ⁻¹' C)
      (∀ t, π t = z → ∃! C, approaches C ∧ t ∈ B C) ∧
      (∀ C, approaches C → ∃! t, π t = z ∧ t ∈ B C) ∧
      (∀ t, π t = z → ∀ C, approaches C → t ∈ B C →
        B C ∈ 𝓝 t ∧ B C ⊆ V t)

class Pieces : Prop where
  info {S T : Type} [TopologicalSpace S] [TopologicalSpace T] [T2Space S]
    {U} (op : IsOpen U) {π : T → S} (h : Piece U π) : BranchInfo U π

/-- Read the centered chart on a piece. -/
def Coordinates.observe (c : Coordinates S) (π : T → S) (t : T) : T → ℂ :=
  c.read (π t) ∘ π

/-- Plotting a family from one smaller piece. -/
structure Stripe (c : Coordinates S) (V : Set S) (π : T → S)
    (n : ι → Bool) (p : ι → ℂ → T) : Prop where
  plot (i) : Plot (c.observe π) (n i) (p i)
  disjoint : Pairwise (Function.onFun Disjoint fun i => p i '' interior patch)
  core (i) : MapsTo (p i) (interior patch) (π ⁻¹' V)
  cover : V ⊆ ⋃ i, (π ∘ p i) '' patch

/-- Project triangulations from smaller pieces. For a family of pieces
partitioning a dense subset of the core, or a single such piece, this gives
a dissection. -/
structure RelayInfo (c : Coordinates S) (U : Set S) (π : T → S) : Prop where
  tri {ι : Type} [Finite ι] {M : Mesh ι} {p} (hp : SmoothTri c U π M p) :
    Dissection (c.observe π) M.neg p
  finer {V} (s : V ⊆ U) (cut : Cutting c V)
    {T' : Type} [TopologicalSpace T'] {π' : T' → S} (piece : Piece V π')
    {f} (proj : Projects π π' f)
    {ι : Type} [Finite ι] {M : Mesh ι} {p} (hp : SmoothTri c V π' M p) :
    Stripe c V π M.neg (fun i => f ∘ p i)
  finer_metric {T' : Type} [TopologicalSpace T'] {π' : T' → S} {f} (proj : Projects π π' f)
    {ι : Type} {p : ι → ℂ → T'} {H g} (r : Reflects c π' (fun a => H a ∘ f) p g) :
    Reflects c π H (fun i => f ∘ p i) g
  single {V} (dense : U ⊆ closure V)
    {ι : Type} [Finite ι] {n : ι → Bool} {p} (hp : Stripe c V π n p) :
    Dissection (c.observe π) n p
  combine {α : Type} [Finite α] {V : α → Set S}
    (sep : Pairwise (Function.onFun Disjoint V)) (dense : U ⊆ closure (⋃ i, V i))
    {ι : α → Type} [∀ a, Finite (ι a)] {n : ∀ a, ι a → Bool} {p : ∀ a, ι a → ℂ → T}
    (hp : ∀ a, Stripe c (V a) π (n a) (p a)) :
    Dissection (c.observe π) (fun i : Sigma ι => n i.1 i.2) (fun i => p i.1 i.2)

universe u

/-- Across two dissections (not necessarily respecting each other's boundaries). -/
class CutCalibration : Prop where
  info {S T : Type} [TopologicalSpace S] [TopologicalSpace T] [T2Space S]
    {c : Coordinates S} {U} {π : T → S} (cut : Cutting c U) (piece : Piece U π) :
    RelayInfo c U π
  overlap {T : Type} [TopologicalSpace T] [T2Space T] {r : T → T → ℂ} {n m p q}
    (hp : Plot r n p) (hq : Plot r m q) {z w} (hz : z ∈ interior patch)
    (hw : w ∈ interior patch) (e : p z = q w) :
    ∃ f : ℂ → ℂ, f z = w ∧ p =ᶠ[𝓝 z] q ∘ f ∧ ContDiffAt ℝ ∞ f z ∧ DifferentiableAt ℝ f z ∧
      0 < sgn n * sgn m * (fderiv ℝ f z).det
  gramAt {S T ι κ : Type} [TopologicalSpace S] [TopologicalSpace T]
    {c : Coordinates S} {π : T → S} {H}
    {p q} {n m} {g : Cloth ι} {h : Cloth κ}
    (rp : Reflects c π H p g) (rq : Reflects c π H q h)
    {i j} (hp : Plot (c.observe π) n (p i)) (hq : Plot (c.observe π) m (q j))
    {z} {f : ℂ → ℂ} (hz : z ∈ interior patch) (hw : f z ∈ interior patch)
    (e : p i =ᶠ[𝓝 z] q j ∘ f) (df : DifferentiableAt ℝ f z) (v : ℂ) :
    ‖h j (f z) (fderiv ℝ f z v)‖ = ‖g i z v‖
  pass {T ι κ : Type} [TopologicalSpace T] [T2Space T] [Finite ι] [Finite κ]
    {r : T → T → ℂ} {n : ι → Bool} {m : κ → Bool} {p q}
    (hp : Dissection r n p) (hq : Dissection r m q) :
    ∃ D : Diff ι κ, D.Oriented n m ∧ D.Matches p q
  gram {S T ι κ : Type} [TopologicalSpace S] [TopologicalSpace T]
    {c : Coordinates S} {π : T → S} {H}
    {p q} {n m} {g : Cloth ι} {h : Cloth κ}
    (rp : Reflects c π H p g) (rq : Reflects c π H q h)
    (hp : Dissection (c.observe π) n p) (hq : Dissection (c.observe π) m q)
    {D : Diff ι κ} (e : D.Matches p q) :
    ∀ i j, ∀ z ∈ (D.e i j).source, ∀ v,
      ‖g i z v‖ ^ 2 = ‖h j (D.e i j z) (fderiv ℝ (D.e i j) z v)‖ ^ 2
  lip {T ι κ : Type} [TopologicalSpace T] [T2Space T] [Finite ι] [Finite κ]
    {r : T → T → ℂ} {n : ι → Bool} {m : κ → Bool} {p q}
    (hp : Dissection r n p) (hq : Dissection r m q)
    {X : Type u} [PseudoMetricSpace X] :
    ∃ C : ℝ≥0, ∀ {F : T → X} {L}, FaceLip L (fun i => F ∘ p i) →
      FaceLip (L * C) (fun j => F ∘ q j)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation
