module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.MeromorphicTransport
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.Rescaling


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice CAT Circuit Filter JetCost
open scoped Topology Kronecker

open Disk

universe u
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {J ι : Type}

/-! ## Lengths -/

/-- Always positive (taking max with 1). -/
def depth (w : ThermalScale ι) (M : ℝ) (b : ι) : ℕ+ :=
  ⟨max 1 ⌊M / w.temp b⌋₊, by omega⟩

def slice (w : ThermalScale ι) (δ : ℝ) (b : ι) : ℕ+ :=
  ⟨max 1 ⌈δ / w.temp b⌉₊, by omega⟩

/-- Scaled span. -/
structure Span (w : ThermalScale ι) (n : ι → ℕ+) (M : ℝ) : Prop where
  pos : 0 < M
  tendsto : Tendsto (fun b => w.temp b * ↑(n b).val) w.U (𝓝 M)

/-- Lengths for jet observation. -/
structure Mesh (w : ThermalScale ι) (n p : ι → ℕ+) (M δ c : ℝ) : Prop where
  depth : Span w n M
  slice : Span w p δ
  two (b) : 2 ≤ (n b).val
  thin (b) : ((p b).val : ℝ) ≤ c * (n b).val

/-! ## Matrices -/

/-- A decay rate (on entries). -/
structure Decay (s : MeromorphicJets.Seed S J) (P : J → Port S) (r : ℝ) : Prop where
  pos : 0 < r
  bound : ∃ C > 0, ∀ i j m l, ‖s.G P i j m l‖ ≤
    C * Real.exp (-r * max (m : ℝ) (l : ℝ))

inductive Wing | minus | plus
  deriving DecidableEq

instance : Fintype Wing :=
  ⟨{.minus, .plus}, by intro x; cases x <;> simp⟩

def Wing.mode : Wing → ℕ → ℤ
  | minus, m => -(m:ℤ) - 1
  | plus,  m => m

variable [Fintype J] [DecidableEq J] [Nonempty J]

abbrev shelf (w : ThermalScale ι) (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
    (n : ι → ℕ+) := ThermalReg.const w J ◇ pmodes w n

variable {w : ThermalScale ι}

abbrev letter (X : ThermalReg w) (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
    (n : ι → ℕ+) := X ◇ shelf w J n

abbrev pad (X : ThermalReg w) (p : ι → ℕ+) := X ◇ pmodes w p

def overX (X : ThermalReg w) {β α : ι → Type} (M : ∀ b, Matrix (β b) (α b) ℂ)
    (b : ι) : Matrix (X b × β b) (X b × α b) ℂ :=
  1 ⊗ₖ M b

section
variable (s : MeromorphicJets.Seed S J) (P : J → Port S)

def curve (n m : ι → ℕ+) (b : ι) := s.mat P (m b) (n b)

def curveTail (n l : ι → ℕ+) (b : ι) :
    Matrix (J × Fin (n b)) (J × Fin (n b)) ℂ :=
  .of fun i j =>
    if i.2.val < (l b).val ∧ j.2.val < (l b).val then 0
    else curve s P n n b i j

def graphMat (X : ThermalReg w) (n : ι → ℕ+) :
    PMat (letter X J n) (letter X J n) :=
  overX X (curve s P n n)

def lens (t : MeromorphicJets.Scope S) (n p : ι → ℕ+) (z : ι → S) (b : ι) :=
  s.jets P t (p b) (n b) (z b)

def jetMat (t : MeromorphicJets.Scope S) (X : ThermalReg w) (n p : ι → ℕ+) (z : ι → S) :
    PMat (pad X p) (letter X J n) :=
  overX X (lens s P t n p z)

end

def dial (n : ι → ℕ+) (e : ι → J → ℂ) (d : Wing) (b : ι) :
    Matrix (J × Fin (n b)) (J × Fin (n b)) ℂ :=
  Matrix.diagonal fun i => Complex.exp (e b i.1 * (d.mode i.2 : ℂ))

def wage (X : ThermalReg w) (n : ι → ℕ+) (e : J → ℝ) (d : Wing) :
    PMat (letter X J n) (letter X J n) :=
  overX X (dial n (fun _ j => e j) d)

/-! ## Raw lattices -/

section
variable [Sound] [HasCellAction] {W : Env ι} {X : ThermalReg W.thermalScale}

def copies (p : ι → ℕ+) (x : Cell W X) : Cell W (pad X p) :=
  x ⊠ cellO W _

def sheet (n : ι → ℕ+) (a : J → Cell W X) : Cell W (letter X J n) :=
  film _ a

/-- Pulled-back letter after wage and common tightening `L`. -/
def clipped (n : ι → ℕ+) (a : J → Cell W X) (e : J → ℝ) (L : ℝ) (d : Wing) :
    Cell W (letter X J n) :=
  shift (project _ (sheet n a) (wage X n (-e) d)) (-L)

variable (s : MeromorphicJets.Seed S J) (P : J → Port S)

/-- Section lattice. -/
def page (n : ι → ℕ+) (a : J → Cell W X) : Cell W (letter X J n) :=
  crop (sheet n a) (sheet n a) (graphMat s P X n)

/-- Positive formula (`M` is the span). -/
def tally (n : ι → ℕ+) (M : ℝ) (a : J → Cell W X) : ℝ :=
  2 * Real.pi * (Fintype.card J * M) *
    leak (sheet n a) (sheet n a) (graphMat s P X n)

/-- Output. -/
def jet (t : MeromorphicJets.Scope S) (n p : ι → ℕ+) (a : J → Cell W X) (z : ι → S) :
    Cell W (pad X p) :=
  project _ (page s P n a) (jetMat s P t X n p z)

end

/-! ## Records (cost) -/

section
variable [Sound] [HasCellAction]

/-- Cost laws at any fixed truncation (`n` of span `M`). -/
structure Records (s : MeromorphicJets.Seed S J) (P : J → Port S)
    {W : Env ι} (X : ThermalReg W.thermalScale) (n : ι → ℕ+) (M : ℝ) : Prop where
  fare : Fare W.thermalScale (graphMat s P X n) 0
  easy : Easy (letter X J n) (letter X J n) (graphMat s P X n)
  tail {r : ℝ} (hr : Decay s P r) {l : ι → ℕ+} {L : ℝ} (hl : Span W.thermalScale l L) :
    Fare W.thermalScale (overX X (curveTail s P n l)) (-r * L)
  strips {a : J → Cell W X} {R : ℝ} (ha : ∀ i, Strip (a i) (cellO W X) R) :
    Strip (sheet n a) (cellO W _) R ∧
    Strip (page s P n a) (cellO W _) R ∧
    Strip (spill (sheet n a) (sheet n a) (graphMat s P X n)) (cellO W _) R
  negative (a : J → Cell W X) :
    tally s P n M a = 2 * Real.pi * (Fintype.card J * M) *
      (vol (sheet n a) - vol (page s P n a))
  nonneg (a : J → Cell W X) : 0 ≤ tally s P n M a
  const (x : Cell W X) : tally s P n M (fun _ => x) = 0
  lip (a b : J → Cell W X) :
    |tally s P n M a - tally s P n M b| ≤
      4 * Real.pi * M * ∑ i, dist (a i) (b i)
  cutoff {l : ι → ℕ+} {r L R : ℝ} (hr : Decay s P r)
      (hl : Span W.thermalScale l L) (hm : 2 * R ≤ r * M) (hL : 2 * R ≤ r * L)
      {a : J → Cell W X} (ha : ∀ i, Strip (a i) (cellO W X) R) :
    tally s P n M a = tally s P l L a
  clip_le {a a' : J → Cell W X} {H : ℝ} {e : J → ℝ} {L r : ℝ}
      (ha : ∀ i, a' i ≤ shift (a i) r)
      (he : ∀ i, |e i| ≤ H) (hL : r + H * M ≤ L) (d : Wing) :
    clipped n a' e L d ≤ sheet n a
  clip_scale (e : J → ℝ) (b : ι) :
    wage X n e .plus b * graphMat s P X n b =
      graphMat s (widen P e) X n b * wage X n e .minus b
  clip_push (a : J → Cell W X) (e : J → ℝ) (L : ℝ) (d : Wing) :
    Pushes (shift (sheet n a) (-L)) (clipped n a e L d) (wage X n (-e) d)
  clip_page (a : J → Cell W X) (e : J → ℝ) (L : ℝ) :
    let c := clipped n a e L
    Pushes (shift (page s (widen P e) n a) (-L))
      (crop (c .minus) (c .plus) (graphMat s P X n)) (wage X n (-e) .minus)
  widen_eq (a : J → Cell W X) (e : J → ℝ) (L : ℝ) :
    let c := clipped n a e L
    tally s (widen P e) n M a =
      2 * Real.pi * (Fintype.card J * M) *
        (vol (c .minus) - vol (crop (c .minus) (c .plus) (graphMat s P X n)))

end

/-! ## View (jets) -/

/-- Jet estimates on this mesh at this tolerance. -/
structure Focus [Sound] [HasCellAction] (s : MeromorphicJets.Seed S J) (P : J → Port S) (t : MeromorphicJets.Scope S)
    {W : Env ι} (X : ThermalReg W.thermalScale) (n p : ι → ℕ+) (R C δ ε : ℝ)
    (z : ι → S) : Prop where
  floats : BoundedSurj W.thermalScale (letter X J n) (pad X p) (jetMat s P t X n p z) ε
  pushes (a : J → Cell W X) :
    Pushes (page s P n a) (jet s P t n p a z) (jetMat s P t X n p z)
  lower {a : J → Cell W X} (ha : ∀ i, Strip (a i) (cellO W X) R) :
    shift (cellO W _) (-R - C * δ) ≤ jet s P t n p a z
  upper {a : J → Cell W X} (ha : ∀ i, Strip (a i) (cellO W X) R) :
    jet s P t n p a z ≤ shift (cellO W _) (R + ε)
  squeeze [Stabilize.{1,1}] [HasInterchange] [Window.Supports]
      {Y : Type u} [MetricSpace Y] [WSpace Y] [Space Y] [DiskSpace Y] [CompleteSpace Y]
      {loc : Y → Cell W X} {D : ℝ} (h : Venue loc D)
      {a : J → Y} {f : S → Y} (hf : Filled P a f)
      (ha : ∀ i, Strip (loc (a i)) (cellO W X) R)
      {x : S} (hx : Tendsto z W.U (𝓝 x)) :
    Strip (jet s P t n p (loc ∘ a) z) (copies p (loc (f x))) ε

/-- Uniform jet observation in origin strip of radius `R`. -/
def View (s : MeromorphicJets.Seed S J) (P : J → Port S) (t : MeromorphicJets.Scope S) (R : ℝ) : Prop :=
  ∃ C > 0, ∃ c > 0, ∃ M₀ > 0, ∀ M ≥ M₀, ∀ ε > 0, ∃ d > 0, ∀ δ, 0 < δ → δ ≤ d →
    ∀ [Sound] [HasCellAction] {ι : Type} {W : Env ι} (X : ThermalReg W.thermalScale)
      {n p : ι → ℕ+}, Mesh W.thermalScale n p M δ c →
    ∀ z : ι → S, (∀ b, z b ∈ MeromorphicJets.wet P) →
      Focus.{u} s P t X n p R C δ ε z

/-! ## Sailing -/

open scoped Matrix.Norms.L2Operator in
/-- Laws for a good seed. -/
structure Harbor (s : MeromorphicJets.Seed S J) (P : J → Port S) : Prop where
  decay : ∃ r, Decay s P r
  norm : ∃ C > 0, ∀ m n, ‖s.mat P m n‖ ≤ C
  hol {t : MeromorphicJets.Scope S} (ht : t.Ready s P)
    {ι : Type} {w : ThermalScale ι} (X : ThermalReg w) (n p : ι → ℕ+) (b : ι) (i j)
    {x : S} (hx : x ∈ MeromorphicJets.wet P) :
    HolAt (fun y => jetMat s P t X n p (fun _ => y) b i j) x
  records [Sound] [HasCellAction] {ι : Type} {W : Env ι} (X : ThermalReg W.thermalScale)
    {n : ι → ℕ+} {M : ℝ} (hn : Span W.thermalScale n M) :
    Records s P X n M
  view {t : MeromorphicJets.Scope S} (ht : t.Ready s P) (R : ℝ) : View.{u} s P t R
  fee_eq [Sound] [HasCellAction] [Stabilize.{1,1}] [HasInterchange] [Window.Supports]
    {ι : Type} {W : Env ι} {X : ThermalReg W.thermalScale}
    {Y : Type u} [MetricSpace Y] [WSpace Y] [Space Y] [DiskSpace Y] [CompleteSpace Y]
    {loc : Y → Cell W X} {D : ℝ} (h : Venue loc D)
    {n : ι → ℕ+} {r M R : ℝ} (hr : Decay s P r)
    (hn : Span W.thermalScale n M) (hm : 2 * R ≤ r * M)
    {a : J → Y} (ha : ∀ i, Strip (loc (a i)) (cellO W X) R) :
    fee P a = tally s P n M (loc ∘ a)

class Sail : Prop where
  harbor {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {s : MeromorphicJets.Seed S J} {P : J → Port S}
    (hP : Legal P) (hs : s.Good P) : Harbor.{u} s P
  pure [Sound] [HasCellAction] [Stabilize.{1,1}] [HasInterchange] [Window.Supports]
    {ι : Type} {W : Env ι} {X : ThermalReg W.thermalScale}
    {Y : Type u} [MetricSpace Y] [WSpace Y] [Space Y] [DiskSpace Y] [CompleteSpace Y]
    {loc : Y → Cell W X} {D : ℝ} (h : Venue loc D) : PureSpace Y

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths
