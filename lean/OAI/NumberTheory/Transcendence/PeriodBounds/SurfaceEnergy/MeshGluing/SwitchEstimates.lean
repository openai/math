module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.Subdivision
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.DisplacementBound

/-!
# Two re-pairing estimates, with switches

*Arithmetic estimates* §C.8, switching errors in the two ways the gluing lemma is used.
This targets even the reading that the quantitative estimates themselves
are results. Cf. solution-side `Flip` for the second estimate in a particular
dyadic case (even though allowing the two copies to have different pairings).

We read the estimates as applying in the indicated procedures, for the
given subdivisions. No construction of subdivisions for all parameters;
the claim is error control on the switching.

* Whole orbits of short edges can be switched, even individually in
  any order, with all the needed guarantees (`Schedule`).
* Cost (`token`): total sampled fee, keeping underlying faces and hole
  profiles, varying sewings. `Code` backs it as actual fee (also sums),
  allowing for treating separate surfaces separately.
* `Rivet`: the two estimates. The count and cost bounds apply to
  the indicated fixed subdivisions; constants uniform.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
open SurfaceMetric MetricMesh OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal

namespace Bobbin
universe u

variable {ι : Type}

section Fee
/-- A single hole is feasible in a triangle, in any realization. -/
def Issued (w : ℝ) (b : Bool) (g : ℂ → (ℂ →L[ℝ] ℂ)) (r : ℂ → ℂ) : Prop :=
  ∀ {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    {ι : Type} [Finite ι] {M : Mesh ι} {h : Cloth ι} {p : ι → ℂ → S},
    M.Realizes h p → ∀ {i}, M.neg i = b → h i = g →
    ∃ P, Sits w r (p i) P

def Pack (g : Cloth ι) (w : ℝ) (r : ι → ℂ → ℂ) (m : ι → Bool) : Prop :=
  ∀ i, Issued w (m i) (g i) (r i)

/-- Fix arbitrary holes as for C.14. -/
structure Holes (ρ σ : ℝ) (g : Cloth ι)
    (w : ℝ) (r : ι → ℂ → ℂ) (m : ι → Bool) : Prop where
  packed : Pack g w r m
  positive : 0 < w
  widths : σ ≤ w ∨ ∀ i, Buffered σ (r i)
  radius (i) : RadiusCriterion ρ (r i)

def token {X : Type u} [MetricSpace X] [WSpace X] [Space X]
    (g : Cloth ι) (w : ℝ) (r : ι → ℂ → ℂ) (a : ι → X) (M : Mesh ι) : ℝ :=
  Classical.epsilon fun t =>
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S)
      (_ : IsSurface S) (p : ι → ℂ → S) (P : ι → Port S),
      M.Realizes g p ∧ (∀ i, Sits w (r i) (p i) (P i)) ∧ fee P a = t

end Fee

section Orbits

/-- Edge orbits for the pair of sewings. -/
def relation (M N : Mesh ι) : Setoid (Edge ι) :=
  Relation.EqvGen.setoid (fun e a => M.twin e = a ∨ N.twin e = a)

def cls (M N : Mesh ι) : Edge ι → Quotient (relation M N) :=
  Quotient.mk _

def changed (M N : Mesh ι) :=
  cls M N '' {e | M.twin e ≠ N.twin e}

/-- Number of orbit switches: one per changed orbit. -/
def count (M N : Mesh ι) : ℕ := (changed M N).ncard

/-- Faces traced in a common space: the copies of an edge have the same
trace, up to reversal. Use on the original surface in the second estimate. -/
def Traces {Y : Type*} (M N : Mesh ι) (f : ι → ℂ → Y) : Prop :=
  ∀ e a, cls M N e = cls M N a →
    (∀ t ∈ Icc (0:ℝ) 1, f e.1 (edge e.2 t) = f a.1 (edge a.2 t)) ∨
    (∀ t ∈ Icc (0:ℝ) 1, f e.1 (edge e.2 t) = f a.1 (edge a.2 (1-t)))

open Classical in
/-- Used for every subset of changed orbits, e.g. switching one at a time. -/
def Setting (M N : Mesh ι) (s : Set (Quotient (relation M N))) (R : Mesh ι) : Prop :=
  R.Closed ∧ R.neg = M.neg ∧ ∀ e, R.twin e = if cls M N e ∈ s then N.twin e else M.twin e

structure Schedule (k : ℕ) {X : Type u} [MetricSpace X] (M N : Mesh ι)
    (f : ι → ℂ → X) (switches radius : ℝ) : Prop where
  howMany : count M N ≤ switches
  bounded (q) : {e | cls M N e = q}.ncard ≤ k
  near (e a) : cls M N e = cls M N a →
    ∀ t ∈ Icc (0:ℝ) 1, dist (f e.1 (edge e.2 t)) (f a.1 (edge a.2 (1/2))) ≤ radius
  constant (q) (hq : q ∈ changed M N) (e) : cls M N e = q → M.twin e ≠ N.twin e
  available (s) : ∃ R, Setting M N s R
  start : Setting M N ∅ M
  stop : Setting M N (changed M N) N
  any : ∀ {s R}, Setting M N s R → R.Bounded k ∧ R.Fits f

def TicketBound (M N : Mesh ι) (T : Mesh ι → ℝ) (cost : ℝ) : Prop :=
  ∀ {s q R R'}, Setting M N s R → Setting M N (insert q s) R' →
    |T R - T R'| ≤ cost

/-- Schedule data and the total error, for fine scale h and
a parameter A (m in the first case). -/
structure Turns (k : ℕ) (C ρ σ : ℝ) {X : Type u} [MetricSpace X] [WSpace X] [Space X]
    (R R' : Mesh ι) (g : Cloth ι)
    (f : ι → ℂ → X) (L h A : ℝ) : Prop where
  one_le : 1 ≤ k
  mesh : R.Bounded k
  smooth : g.Smooth
  bounded : g.Bounded k
  lip : FaceLip (k * L * h : ℝ).toNNReal f
  orient : R'.neg = R.neg
  schedule : Schedule k R R' f (k / (A * h^2)) (2*k * L * h)
  price : count R R' * (C * L^2 * h^2) ≤ k*C * L^2 / A
  bound {w : ℝ} {r : ι → ℂ → ℂ} (holes : Holes ρ σ g w r R.neg)
      (x : ι → ℂ) (hx : ∀ i, x i ∈ patch) :
    let T := token g w r (fun i => f i (x i))
    TicketBound R R' T (C * L^2 * h^2) ∧
      |T R - T R'| ≤ k*C * L^2 / A

end Orbits

variable {κ τ : Type}

/-- Two copies (indexed by Bool). -/
def doubled (g g' : Cloth κ) : Cloth (κ × Bool) :=
  fun i => cond i.2 (g' i.1) (g i.1)

/-- The switching estimates (for the given subdivisions),
uniform for fixed geometry. See `Code` also for energy-free
reading of the fees and for traces of the switched edges. -/
structure Rivet : Prop where
  /-- Match two re-pairings. Scale 1/m. -/
  single : ∀ (n : ℕ) (K : ℝ), 1 ≤ K →
    ∃ (k : ℕ), ∀ (ρ σ : ℝ), 0 < ρ → 0 < σ → ∃ C > (0:ℝ), ∀
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [Nonempty X] [PureSpace X]
      {ι κ : Type} [Finite ι] [Finite κ]
      {M N : Mesh ι} {R R' : Mesh κ}
      {g : Cloth ι} {f : ι → ℂ → X} {L : ℝ≥0}
      {m : ℝ} {s : Slant ι κ},
      Nat.card ι ≤ n → M.Closed → N.Closed → M.neg = N.neg →
      g.Smooth → g.Bounded K → FaceLip L f → M.Fits f → N.Fits f →
      1 ≤ m → Scale K m⁻¹ s.op → s.Facets M R → s.Facets N R' →
      Turns k C ρ σ R R' (s.cloth g) (s.prev f) L m⁻¹ m
  /-- From the two surfaces to doubles of tiles. -/
  twin : ∀ (n : ℕ) (K : ℝ), 1 ≤ K →
    ∃ (k : ℕ), ∀ (ρ σ : ℝ), 0 < ρ → 0 < σ → ∃ C > (0:ℝ), ∀
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [Nonempty X] [PureSpace X]
      {ι κ τ : Type} [Finite ι] [Finite κ] [Finite τ]
      {M : Mesh ι} {P : Mesh κ} {R R' : Mesh τ}
      {g g' : Cloth ι} {f : ι → ℂ → X} {L : ℝ≥0}
      {A h : ℝ} {s : Slant ι κ} {t : Slant (κ × Bool) τ},
      Nat.card ι ≤ n → M.Closed →
      g.Smooth → g'.Smooth → g.Bounded K → g'.Bounded K →
      FaceLip L f → M.Fits f →
      1 ≤ A → 0 < h → Scale K (A*h) s.op → Scale K A⁻¹ t.op →
      s.Facets M P → t.Facets (P.stack P.rev) R → t.Facets P.split R' →
      let v := t.cloth (doubled (s.cloth g) (s.cloth g'))
      Turns k C ρ σ R R' v (t.prev (s.prev f ∘ Prod.fst)) L h A

/-! ## Calibration -/

namespace Slant
variable (t : Slant (κ × Bool) τ)

/-- The layer with second coordinate b. -/
def layer (b : Bool) : Slant κ {x // (t.host x).2 = b} where
  host j := (t.host j.1).1
  origin j := t.origin j.1
  op j := t.op j.1

/-- The tile and its negative. -/
def tile (i : κ) : Slant Bool {x // (t.host x).1 = i} where
  host j := (t.host j.1).2
  origin j := t.origin j.1
  op j := t.op j.1
end Slant

structure Code : Prop where
  /-- Changes only along parent boundaries. -/
  shore {ι κ : Type} {M N : Mesh ι} {R R' : Mesh κ} {s : Slant ι κ}
      (h : s.Facets M R) (h' : s.Facets N R') (sg : M.neg = N.neg)
      {e} (he : R.twin e ≠ R'.twin e) :
    MapsTo (s.atPt e.1 ∘ R.side e) (Icc 0 1) (interior patch)ᶜ
  rev {ι κ : Type} {M : Mesh ι} {R : Mesh κ}
      {s : Slant ι κ} : s.Facets M R → s.Facets M.rev R.rev
  layers {κ τ : Type} {P : Mesh κ} {R : Mesh τ}
      {t : Slant (κ × Bool) τ} (ht : t.Facets (P.stack P.rev) R) (b : Bool) :
    ∃ N, (t.layer b).Facets (cond b P.rev P) N ∧
      N.Component R Subtype.val ∧
      ∀ g g', (t.layer b).cloth (cond b g' g) = t.cloth (doubled g g') ∘ Subtype.val
  tiles {κ τ : Type} {P : Mesh κ} {R : Mesh τ}
      {t : Slant (κ × Bool) τ} (ht : t.Facets P.split R) (i : κ) :
    ∃ N, (t.tile i).Facets (Mesh.pair (P.neg i)) N ∧
      N.Component R Subtype.val ∧
      ∀ g, (t.tile i).cloth (g ∘ Prod.mk i) = t.cloth g ∘ Subtype.val
  traces {ι κ τ : Type} {M : Mesh ι} {P : Mesh κ} {R R' : Mesh τ}
      {s : Slant ι κ} {t : Slant (κ × Bool) τ} (hs : s.Facets M P)
      (hR : t.Facets (P.stack P.rev) R) (hR' : t.Facets P.split R')
      {S : Type} {p : ι → ℂ → S} (hp : M.Fits p) :
    let q := t.prev (s.prev p ∘ Prod.fst)
    Traces R R' q ∧ ∀ {s J}, Setting R R' s J → J.Fits q
  /-- Fee identity and profile feasibility. -/
  fees
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [Nonempty X] [PureSpace X]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {ι : Type} [Finite ι] {M : Mesh ι} {g : Cloth ι} {p : ι → ℂ → S}
      {w : ℝ} {r : ι → ℂ → ℂ} {P : ι → Port S}
      (hp : M.Realizes g p) (hw : 0 < w) (hs : ∀ i, Sits w (r i) (p i) (P i))
      (a : ι → X) :
    Pack g w r M.neg ∧ token g w r a M = fee P a
  blocks
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [Nonempty X] [PureSpace X]
      {ι : Type} [Finite ι] {M : Mesh ι} {g : Cloth ι} {w : ℝ} {r : ι → ℂ → ℂ}
      (m : M.Closed) (hg : g.Smooth) (hw : 0 < w)
      {I : Type} [Finite I] {tag : ι → I}
      {N : ∀ i, Mesh {x // tag x = i}}
      (hn : ∀ i, (N i).Component M Subtype.val) (a : ι → X) :
    (Pack g w r M.neg ↔ ∀ i, Pack (g ∘ Subtype.val) w (r ∘ Subtype.val) (N i).neg) ∧
    (Pack g w r M.neg →
      token g w r a M =
        ∑' i : I, token (g ∘ Subtype.val) w (r ∘ Subtype.val) (a ∘ Subtype.val) (N i))

end Bobbin
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
