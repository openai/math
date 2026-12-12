module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.LocalApproximation

/-!
# Stretched

*Arithmetic estimates* §C7 (6518), smooth triangulation.

Also §§C.8–C.9. Hedge/backing on comparison of triangulations,
cuts and reparametrizations. In an assembly, compare even across
different seam choices. Condition: open face overlaps have smooth
coordinate changes with bounded first derivatives both ways. We
get a.e. matching **and** transfer Lipschitz bounds, including on
a single new trial face (no full repartition needed).

Similar syntax to Diff+Transfer; cf. `Plot.openFace`.
Uses the linking condition from MetricVelocity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation

open Filter Set MetricMesh Topology
open scoped ContDiff
open scoped NNReal

variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
variable {ι κ : Type}

/-- A topological face. -/
structure Sel (p : ℂ → S) : Prop where
  continuous : ContinuousOn p patch
  embedding : IsOpenEmbedding ((interior patch).domRestrict p)

structure BandTables (p : ι → ℂ → S) : Prop where
  face (i) : Sel (p i)
  disjoint : Pairwise (Function.onFun Disjoint fun i => p i '' interior patch)
  cover (x : S) : ∃ i z, z ∈ patch ∧ p i z = x

variable {p q : ℂ → S}

/-- Open face chart. -/
def Sel.gate (hp : Sel p) : OpenPartialHomeomorph ℂ S :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((injOn_iff_injective.mpr hp.embedding.injective).toPartialEquiv _ _)
    (hp.continuous.mono interior_subset) hp.embedding.isOpenMap isOpen_interior

/-- Coordinate change between open faces. -/
def Sel.rotate (hp : Sel p) (hq : Sel q) : OpenPartialHomeomorph ℂ ℂ :=
  hp.gate.trans hq.gate.symm

/-- Coordinate change respects orientation; smooth. -/
structure Turns (a b : Bool) (hp : Sel p) (hq : Sel q) : Prop where
  smooth : ContDiffOn ℝ ∞ (hp.rotate hq) (hp.rotate hq).source
  pos (z) (hz : z ∈ (hp.rotate hq).source) :
    0 < sgn a * sgn b * (fderiv ℝ (hp.rotate hq) z).det

def Spans (C : ℝ≥0) (hp : Sel p) (hq : Sel q) : Prop :=
  ∀ z ∈ (hp.rotate hq).source, ‖fderiv ℝ (hp.rotate hq) z‖ ≤ C

/-- Open face overlap: smooth compatible parameters in both presentations,
with bounded first derivatives. -/
structure Twist (C : ℝ≥0) (a b : Bool) (hp : Sel p) (hq : Sel q) : Prop where
  turns : Turns a b hp hq
  spans : Spans C hp hq
  back : Spans C hq hp

/-- For comparing two coordinate systems on one piece, related
by a smooth regular reparametrization. The first derivatives are bounded
near every point of the piece, viewing on the core `U`. -/
def Rechart (U : Set S) (g h : S → S → ℂ) : Prop :=
  ∀ x, ∃ B, ∀ᶠ y in 𝓝 x, y ∈ U →
    ∃ f : ℂ → ℂ, h x =ᶠ[𝓝 y] f ∘ g x ∧ ContDiffAt ℝ ∞ f (g x y) ∧
      0 < (fderiv ℝ f (g x y)).det ∧ ‖fderiv ℝ f (g x y)‖ ≤ B

universe u

/-- A trial triangular subpiece of a canvas, e.g.,
a fine face in a cut or other presentation. -/
structure ThreadConclusion {p : ι → ℂ → S}
    (hp : BandTables p) (hq : Sel q) (C : ℝ≥0) : Prop where
  divides : Divides (fun i => (hq.rotate (hp.face i)).source)
  lip {X : Type u} [MetricSpace X] {f : ι → ℂ → X} {L} (hf : FaceLip L f)
    {k : ℂ → X} (h : ∀ i, MetricVelocity.Links q (p i) k (f i)) : LipschitzOnWith (L*C) k patch

theorem plotSel {p : ℂ → S} {g a} (hp : Plot g a p) : Sel p :=
  ⟨hp.continuous, hp.interior⟩

structure StretchInfo (S : Type) [TopologicalSpace S] : Prop where
  rotate {p q : ℂ → S} (hp : Sel p) (hq : Sel q) :
    (hp.rotate hq).source = interior patch ∩ p ⁻¹' (q '' interior patch) ∧
    (hp.rotate hq).symm = hq.rotate hp ∧
    ∀ z ∈ interior patch, ∀ w ∈ interior patch,
      (p z = q w ↔ z ∈ (hp.rotate hq).source ∧ hp.rotate hq z = w)
  rotate_eq {p q : ℂ → S} (hp : Sel p) (hq : Sel q) :
    EqOn p (q ∘ hp.rotate hq) (hp.rotate hq).source
  symm {p q : ℂ → S} {hp : Sel p} {hq : Sel q} {C a b} :
    Twist C a b hp hq → Twist C b a hq hp
  canvas {ι : Type} {p : ι → ℂ → S} {g n} (hp : Dissection g n p) : BandTables p
  presents {ι : Type} [Finite ι] {M : Mesh ι} {p : ι → ℂ → S} (hp : M.Presents p) : BandTables p
  move {ι T : Type} [TopologicalSpace T] (F : S ≃ₜ T)
    {p : ι → ℂ → S} {g n} (hp : Dissection g n p) :
    Dissection (fun x y => g (F.symm x) (F.symm y)) n (fun i => F ∘ p i)
  test {ι : Type} [Finite ι] {p : ι → ℂ → S} (hp : BandTables p)
    {q : ℂ → S} (hq : Sel q)
    {C} {n : ι → Bool} {b} (h : ∀ i, Twist C (n i) b (hp.face i) hq) :
    ThreadConclusion.{u} hp hq C
  diff {ι κ : Type} [Finite ι] [Finite κ] {p : ι → ℂ → S} {q : κ → ℂ → S}
    (hp : BandTables p) (hq : BandTables q)
    {C} {n : ι → Bool} {m : κ → Bool} (h : ∀ i j, Twist C (n i) (m j) (hp.face i) (hq.face j)) :
    ∃ D : Diff ι κ, D.Oriented n m ∧ D.Matches p q ∧
      ∀ i j, D.e i j = (hp.face i).rotate (hq.face j)
  length {ι κ : Type} [Finite ι] {p : ι → ℂ → S} (hp : BandTables p)
    {q : κ → ℂ → S} (hq : ∀ j, Sel (q j))
    {C} {n : ι → Bool} {m : κ → Bool} (h : ∀ i j, Twist C (n i) (m j) (hp.face i) (hq j))
    {x y d} (t : Trail q x y d) {r : ℝ} (hr : 0 < r) :
    tread p r x y ≤ C * d
  metric {ι κ : Type} [Finite ι] [Finite κ] {p : ι → ℂ → S} {q : κ → ℂ → S}
    (hp : ∀ i, Sel (p i)) (hq : ∀ j, Sel (q j))
    {n : ι → Bool} {m : κ → Bool} (t : ∀ i j, Turns (n i) (m j) (hp i) (hq j))
    {g : Cloth ι} {h : Cloth κ} (hg : g.Smooth) (hh : h.Smooth)
    (equal : ∀ i j,
      let e := (hp i).rotate (hq j)
      ∀ z ∈ e.source, ∀ v, ‖g i z v‖ ^ 2 = ‖h j (e z) (fderiv ℝ e z v)‖ ^ 2) :
    ∃ C, ∀ i j, Twist C (n i) (m j) (hp i) (hq j)
  same (U : Set S) (g : S → S → ℂ) : Rechart U g g
  rechart {ι κ : Type} [Finite ι] [Finite κ] {p : ι → ℂ → S} {q : κ → ℂ → S}
    {g h : S → S → ℂ} {U} (r : Rechart U g h) (s : Rechart U h g)
    {n : ι → Bool} {m : κ → Bool}
    (hp : ∀ i, Plot g (n i) (p i)) (hq : ∀ j, Plot h (m j) (q j))
    (core : ∀ i, MapsTo (p i) (interior patch) U) :
    ∃ C, ∀ i j, Twist C (n i) (m j) (plotSel (hp i)) (plotSel (hq j))

class Stretches : Prop where
  info (S : Type) [TopologicalSpace S] [T2Space S] : StretchInfo.{u} S

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation
