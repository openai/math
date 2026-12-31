module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Box infimum slopes (API)

Paper 4, `arcs:slopes` (the consequences used here).

Boxes `P.box x d` are indexed by a center `x` and depths `d` in an open convex domain.
A Window around `d` encodes sufficiently accurate local digits, through top precision `hi`.
The input to the slope inequalities is `Compared` (a star mean inequality for two very
restricted shapes of rational variation of the digits). `Regular` asks for a
cover by such Windows. `Kit` packages the slope inequalities.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slope

open Set

structure Pit (α X Y : Type) where
  D : Set (α → ℝ)
  open_D : IsOpen D
  convex_D : Convex ℝ D
  box : X → (α → ℝ) → Set Y
  anti (x) : AntitoneOn (box x) D
  nonempty (x) {d} : d ∈ D → (box x d).Nonempty

variable {α X Y : Type} (P : Pit α X Y)

def Pit.value (p : Y → ℝ) (x : X) (d : α → ℝ) : ℝ :=
  sInf (p '' P.box x d)

theorem Pit.value_le {p : Y → ℝ} (hp : BddBelow (range p)) {x : X} {d : α → ℝ} {y : Y}
    (hy : y ∈ P.box x d) :
    P.value p x d ≤ p y :=
  csInf_le (hp.mono (image_subset_range _ _)) (mem_image_of_mem _ hy)

theorem Pit.le_value {p : Y → ℝ} {x : X} {d : α → ℝ} (hd : d ∈ P.D) {b : ℝ}
    (h : ∀ y ∈ P.box x d, b ≤ p y) :
    b ≤ P.value p x d :=
  le_csInf ((P.nonempty x hd).image _) (by rintro _ ⟨y, hy, rfl⟩; exact h y hy)

theorem Pit.value_mono {p : Y → ℝ} (hp : BddBelow (range p)) (x : X) :
    MonotoneOn (P.value p x) P.D :=
  fun _ ha _ hb hab => P.le_value hb fun _ hy => P.value_le hp (P.anti x ha hb hab hy)

/-- A local window of depths for a center `x`. The digit test is normalized to the
lower depths: on the base box `P.box x lo` all digits are integral. -/
structure Pit.Window (K : Type) [NontriviallyNormedField K] where
  x : X
  lo : α → ℝ
  hi : α → ℝ
  valid : Icc lo hi ⊆ P.D
  digit : Y → α → K
  central {d} : d ∈ Icc lo hi →
    P.box x d = {y ∈ P.box x lo | ∀ i, ‖digit y i‖ ≤ Real.exp (lo i - d i)}

variable {P} {K : Type} [NontriviallyNormedField K] (W : P.Window K)

def Pit.Window.band : Set (α → ℝ) :=
  {d | ∀ i, W.lo i < d i ∧ d i < W.hi i}

theorem Pit.Window.band_subset : W.band ⊆ P.D :=
  fun _ hd => W.valid ⟨fun i => (hd i).1.le, fun i => (hd i).2.le⟩

def Pit.Window.Roots (x : X) (a : α → K) : Prop :=
  ∀ ⦃d⦄, d ∈ Icc W.lo W.hi →
    P.box x d = {y ∈ P.box W.x W.lo | ∀ i, ‖W.digit y i - a i‖ ≤ Real.exp (W.lo i - d i)}

theorem Pit.Window.roots_zero : W.Roots W.x 0 := by
  intro d hd
  simpa only [Pi.zero_apply, sub_zero] using W.central hd

def Pit.Window.Full : Prop :=
  ∀ a : α → K, (∀ i, ‖a i‖ ≤ 1) → ∃ x, W.Roots x a

/-- Test star: unit Gauss point with legs of length `t` towards infinity and
the holes. Variations bounded on the doubled star. Test through `o` in a side disk. -/
structure Star (K : Type) [NontriviallyNormedField K] (ι : Type) where
  t : ℝ
  pos : 0 < t
  strict : ∃ w : K, ‖w‖ = Real.exp t
  hole : ι → K
  inside (i) : ‖hole i‖ ≤ 1
  sep : Pairwise fun i j => ‖hole i - hole j‖ = 1
  o : K
  center : ‖o‖ ≤ 1
  away (i) : ‖o - hole i‖ = 1

variable {ι : Type}

def Star.Wide (s : Star K ι) (z : K) : Prop :=
  ‖z‖ ≤ Real.exp (2 * s.t) ∧ ∀ i, Real.exp (-(2 * s.t)) ≤ ‖z - s.hole i‖

structure Star.Safe (s : Star K ι) (δ : K → α → K) : Prop where
  shape :
    (∃ b : α → K, ∀ z i, δ z i = b i * z) ∨
      (0 ∈ range s.hole ∧ ∃ (b : α → K) (n : α → ℤ), ∀ z i, δ z i = b i * (z ^ n i - 1))
  van : δ s.o = 0
  small (z) : s.Wide z → ∀ i, ‖δ z i‖ ≤ 1

def Pit.Window.step (y : Y) (a : α → K) : Set Y :=
  {y' ∈ P.box W.x W.lo |
    ∀ i, ‖W.digit y' i - (W.digit y i + a i)‖ ≤ Real.exp (W.lo i - W.hi i)}

def Pit.Window.Compared (p : Y → ℝ) : Prop :=
  ∀ y ∈ P.box W.x W.lo, ∀ {ι : Type} [Fintype ι] (s : Star K ι) (δ : K → α → K), s.Safe δ →
    ∀ (u : ℝ) (v : ι → ℝ),
      (∀ z : K, ‖z‖ = Real.exp s.t → ∀ y' ∈ W.step y (δ z), u ≤ p y') →
      (∀ j z, ‖z - s.hole j‖ = Real.exp (-s.t) → ∀ y' ∈ W.step y (δ z), v j ≤ p y') →
      u + ∑ j, v j ≤ (1 + Fintype.card ι : ℝ) * p y

variable (P K) in
structure Pit.Regular (p : Y → ℝ) : Prop where
  bdd : BddBelow (range p)
  cover (x) {d} : d ∈ P.D → ∃ W : P.Window K, W.x = x ∧ d ∈ W.band ∧ W.Compared p

/-- A grid of residue children at turn depths `d`: actual digit lifts (kept fixed
per axis) and re-rooted center for each tuple. -/
structure Pit.Window.Grid (d : α → ℝ) (q : α → ℕ) where
  pos (i) : 0 < q i
  a (i) : Fin (q i) → K
  child : (∀ i, Fin (q i)) → X
  depth (i) : ∃ z : K, ‖z‖ = Real.exp (W.lo i - d i)
  inside (i j) : ‖a i j‖ ≤ Real.exp (W.lo i - d i)
  sep (i) : Pairwise fun j k => ‖a i j - a i k‖ = Real.exp (W.lo i - d i)
  roots (l) : W.Roots (child l) (fun i => a i (l i))

structure Inequalities {α X Y K : Type} [Fintype α] [NontriviallyNormedField K]
    (P : Pit α X Y) (p : Y → ℝ) (_hp : P.Regular K p) : Prop where
  concave (x) : ConcaveOn ℝ P.D (P.value p x)
  shell (W : P.Window K) (full : W.Full) {d} (hd : d ∈ W.band)
    (hs : ∀ i, ∃ z : K, ‖z‖ = Real.exp (W.lo i - d i))
    {b : ℝ} (hb : P.value p W.x d < b) :
    ∃ y ∈ P.box W.x d, (∀ i, ‖W.digit y i‖ = Real.exp (W.lo i - d i)) ∧ p y < b
  grid (W : P.Window K) (hw : W.Compared p) (full : W.Full) {d} (hd : d ∈ W.band)
    {q} (G : W.Grid d q) (w : α → ℝ) (hw' : 0 ≤ w) {T τ : ℝ} (hT : 0 < T) (hτ : 0 < τ)
    (hout : d + T • (fun i => q i * w i) ∈ P.D) (hin : d - τ • w ∈ P.D) :
    ∃ l, P.value p (G.child l) (d + T • (fun i => q i * w i)) ≤ P.value p W.x d +
      (P.value p W.x d - P.value p W.x (d - τ • w)) * T / τ
  torus [DecidableEq α] (W : P.Window K) (hw : W.Compared p) (full : W.Full) {d}
    (hd : d ∈ W.band) {x a} (hx : W.Roots x a) (ha : ∀ i, ‖a i‖ = Real.exp (W.lo i - d i))
    {T η : ℝ} (hT : 0 < T) (hη : 0 < η)
    (hout : d + T • (1 : α → ℝ) ∈ P.D)
    (hneg : d - η • (1 : α → ℝ) ∈ P.D)
    (hpos : ∀ i, d + Pi.single i η ∈ P.D) :
    P.value p x (d + T • (1 : α → ℝ)) ≤ P.value p W.x d +
      (((Fintype.card α : ℝ) + 1) * P.value p W.x d -
        P.value p W.x (d - η • (1 : α → ℝ)) -
        ∑ i, P.value p W.x (d + Pi.single i η)) * T / η

def Kit : Prop :=
  ∀ {α X Y K : Type} [Fintype α] [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K]
    {P : Pit α X Y} {p : Y → ℝ} (hp : P.Regular K p), Inequalities P p hp

end OAI.NumberTheory.Langlands.LatticeModifications.Slope
