module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Coordinates
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.BitTests

/-!
# Speeds (*Arithmetic estimates* §G)

A `ComplexState ... Unit` satisfying `Maxwell` is a node.
The unipotent shear is **upper** triangular on wires:
`upper z` on a pair `a b` shears from `a` to `b` by `-z` on labels.
We include formulas for converting to lower triangular shears and for phase symmetry.
Speeds can take the value infinity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec
open Filter MeasureTheory OAI.NumberTheory.Transcendence.Schanuel CAT
open scoped Topology ComplexConjugate ENNReal Matrix.Norms.Frobenius

variable [Digit] {A : Arena} {t : Therm}

local notation "N" => ComplexState A t Unit

/-- The speed under dilation on labels. -/
def speed (a : N) : ℝ≥0∞ :=
  ⨆ s : ℝ, ENNReal.ofReal (dist (a.dial s) a / |s|)

def DilationSpeedBound (a : N) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ s : ℝ, dist (a.dial s) a ≤ B * |s|

def move (a b : N) (z : ℂ) : ℝ :=
  dist ((pair a b).wire (upper z)) (pair a b)

def shearSpeed (a b : N) : ℝ≥0∞ :=
  ⨆ z : ℂ, ENNReal.ofReal (move a b z / ‖z‖)

def OrbitLip {ι : Type} [Fintype ι] [DecidableEq ι] (x : ComplexState A t ι) : Prop :=
  ∃ B, OrbitBound x B

/-- Either comparator: ordinary (`false`) or normalized (`true`). -/
def down (m : Bool) (a b : N) : N := if m then a.normalizedLow b else a.lowOut b
def up (m : Bool) (a b : N) : N := if m then a.normalizedHigh b else a.highOut b
def loss (m : Bool) : ℝ := if m then 2 else 1

/-- Two bounds for a pair of displacements, one by the min and one by the sum. -/
def MinSum (x y z w : ℝ) : Prop :=
  z ≤ min x y ∧ w ≤ x + y

/-- Two bounds for shear speeds, stated in terms of testing arbitrary real upper bounds.
`P, Q` are the tests on the two inputs, `R, S` on the better and worse output. -/
structure Rules (c : ℝ) (P Q R S : ℝ → Prop) : Prop where
  left {B : ℝ} : P B → R (c * B)
  right {B : ℝ} : Q B → R (c * B)
  sum {B C : ℝ} : P B → Q C → S (c * (B + C))

/-- Successive comparison, with free choice of inputs at each round. -/
def rounds (s : Set N) : ℕ → Set N
  | 0 => s
  | n+1 =>
    let S := rounds s n
    S ∪ {z | ∃ m : Bool, ∃ a ∈ S, ∃ b ∈ S, z = down m a b ∨ z = up m a b}

def Together (s : Set N) (B : ℝ) : Prop :=
  0 ≤ B ∧ (∀ a ∈ s, a.Maxwell) ∧ ∀ a ∈ s, ∀ b ∈ s, ShearBound a b B

/-- Like `rounds`, from a family rather than a set (so slots may distinguish
copies), this time requiring distinct input slots for each comparison. -/
structure Pack where
  slots : Type
  node : slots → N

def Pack.adjoin (p : Pack (A := A) (t := t)) (m : Bool) (i j : p.slots) :=
  let a := p.node i
  let b := p.node j
  Pack.mk (p.slots ⊕ Bool)
    (Sum.elim p.node (fun u => bif u then up m a b else down m a b))

def expansions (p : Pack (A := A) (t := t)) : ℕ → Set (Pack (A := A) (t := t))
  | 0 => {p}
  | n+1 => {q | ∃ p' ∈ expansions p n, ∃ m i j, i ≠ j ∧ q = p'.adjoin m i j}

def Separate (p : Pack (A := A) (t := t)) (B : ℝ) : Prop :=
  0 ≤ B ∧ (∀ i, (p.node i).Maxwell) ∧ ∀ i j, i ≠ j → ShearBound (p.node i) (p.node j) B

structure SpeedAt : Prop where
  dial_iff {a : N} {B : ℝ} (h : 0 ≤ B) :
    DilationSpeedBound a B ↔ speed a ≤ ENNReal.ofReal B
  shear_iff {a b : N} {B : ℝ} (h : 0 ≤ B) :
    ShearBound a b B ↔ shearSpeed a b ≤ ENNReal.ofReal B
  bound_speed {a : N} (h : speed a ≠ ⊤) : DilationSpeedBound a (speed a).toReal
  bound_ne_top {a : N} {B : ℝ} (h : DilationSpeedBound a B) : speed a ≠ ⊤
  speed_le {a : N} {B : ℝ} (h : DilationSpeedBound a B) : (speed a).toReal ≤ B
  speed_limit (a : N) : Tendsto
    (fun s => ENNReal.ofReal (dist (a.dial s) a / |s|)) (𝓝[≠] 0) (𝓝 (speed a))
  lower_eq (a b : N) (z : ℂ) :
    dist ((pair b a).wire (lower z)) (pair b a) = move a b z
  move_phase {a b : N} (ha : a.Maxwell) (hb : b.Maxwell) {z w : ℂ} (he : ‖z‖ = ‖w‖) :
    move a b z = move a b w
  shear_limit {a b : N} (ha : a.Maxwell) (hb : b.Maxwell) : Tendsto
    (fun z => ENNReal.ofReal (move a b z / ‖z‖)) (𝓝[≠] 0) (𝓝 (shearSpeed a b))
  lower_limit {a b : N} (ha : a.Maxwell) (hb : b.Maxwell) : Tendsto
    (fun z => ENNReal.ofReal (dist ((pair a b).wire (lower z)) (pair a b) / ‖z‖))
    (𝓝[≠] 0) (𝓝 (shearSpeed b a))
  move_out {a b c : N} (ha : a.Maxwell) (hb : b.Maxwell) (hc : c.Maxwell) (z : ℂ) :
    MinSum (move a c z) (move b c z) (move (a.highOut b) c z) (move (a.lowOut b) c z)
  move_in {a b c : N} (ha : a.Maxwell) (hb : b.Maxwell) (hc : c.Maxwell) (z : ℂ) :
    MinSum (move c a z) (move c b z) (move c (a.lowOut b) z) (move c (a.highOut b) z)
  shear_out {a b c : N} (ha : a.Maxwell) (hb : b.Maxwell) (hc : c.Maxwell) (m : Bool) :
    Rules (loss m) (ShearBound a c) (ShearBound b c)
      (ShearBound (up m a b) c) (ShearBound (down m a b) c)
  shear_in {a b c : N} (ha : a.Maxwell) (hb : b.Maxwell) (hc : c.Maxwell) (m : Bool) :
    Rules (loss m) (ShearBound c a) (ShearBound c b)
      (ShearBound c (down m a b)) (ShearBound c (up m a b))
  finite {s : Set N} {B : ℝ} (h : Together s B) (n : ℕ) :
    Together (rounds s n) (16^n * B)
  local_dial {a : N} (ha : a.Maxwell) (hl : a.Localized) :
    DilationSpeedBound a (100 * t.width)
  localized_shear {a : N} (ha : a.Maxwell) (hl : a.Localized) :
    ShearBound a a (200 * t.width)
  dial_finite {s : Set N} {B : ℝ} (h0 : 0 ≤ B)
    (h : ∀ a ∈ s, a.Maxwell ∧ DilationSpeedBound a B) (n : ℕ) :
    ∀ a ∈ rounds s n, a.Maxwell ∧ DilationSpeedBound a ((16 : ℝ)^n * B)
  orbitLip_iff {ι : Type} [Fintype ι] [DecidableEq ι] {x : ComplexState A t ι} :
    OrbitLip x ↔
      LocallyLipschitzOn {g : Matrix ι ι ℂ | g.det ≠ 0} (fun g => x.wire g)
  family_of {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → N) {B : ℝ}
    (h0 : 0 ≤ B) (h : ∀ i, (f i).Maxwell) (hd : ∀ i, DilationSpeedBound (f i) B)
    (hs : ∀ i j, i ≠ j → ShearBound (f i) (f j) B) :
    OrbitBound (StateSpace.cfamily f) ((Fintype.card ι : ℝ) ^ 2 * B)
  family_pair {ι : Type} [Fintype ι] [DecidableEq ι] {f : ι → N} {B : ℝ}
    (h : OrbitBound (StateSpace.cfamily f) B) {i j : ι} (hne : i ≠ j) :
    OrbitBound (pair (f i) (f j)) B
  pair_self {a : N} (ha : a.Maxwell) {B : ℝ} (hd : DilationSpeedBound a B) :
    OrbitBound (pair a a) (8 * B)
  pair_dial {a b : N} {B : ℝ} (h : OrbitBound (pair a b) B) : DilationSpeedBound a B
  pair_rev {a b : N} {B : ℝ} (h : OrbitBound (pair a b) B) : OrbitBound (pair b a) B

structure MoreSpeedAt : Prop where
  speed_dial (a : N) (s : ℝ) : speed (a.dial s) = speed a
  dial_dist {a : N} {B : ℝ} (h : DilationSpeedBound a B) (s r : ℝ) :
    dist (a.dial s) (a.dial r) ≤ B * |s - r|
  shear_mono {a b : N} {B C : ℝ} (h : ShearBound a b B) (hle : B ≤ C) : ShearBound a b C
  shear_dial {a b : N} {B : ℝ} (h : ShearBound a b B) (s r : ℝ) :
    ShearBound (a.dial s) (b.dial r) (Real.exp (s-r) * B)
  shear_conj {a b : N} {B : ℝ} (h : ShearBound a b B) : ShearBound a.conj b.conj B
  shear_slice {a b : N} {B : ℝ} (h : ShearBound a b B) (s : t.Span) :
    ShearBound (a.sliceLow s) (b.sliceLow s) B ∧ ShearBound (a.sliceHigh s) (b.sliceHigh s) B
  shear_shift {a b : N} {B : ℝ} (h : ShearBound a b B) (s : ℝ) :
    ShearBound (a.shift s) (b.shift s) B
  shear_rebase {a b : N} {B : ℝ} (h : ShearBound a b B)
      (t' : Therm) (ht : t'.width = t.width) :
    ShearBound (a.rebase t') (b.rebase t') B
  shear_self {a : N} (ha : a.Maxwell) {B : ℝ} (hd : DilationSpeedBound a B) :
    ShearBound a a (2 * B)
  family_move {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → N) {i j : ι} (hne : i ≠ j) (z : ℂ) :
    dist ((StateSpace.cfamily f).wire (1 + Matrix.single i j z)) (StateSpace.cfamily f) =
      move (f i) (f j) z
  family_dial {ι : Type} [Fintype ι] [DecidableEq ι] {f : ι → N} {B : ℝ}
    (h : OrbitBound (StateSpace.cfamily f) B) (i : ι) : DilationSpeedBound (f i) B
  orbitMono {ι : Type} [Fintype ι] [DecidableEq ι] {x : ComplexState A t ι} {B C : ℝ}
    (h : OrbitBound x B) (hle : B ≤ C) : OrbitBound x C
  direct {ι : Type} [Fintype ι] [DecidableEq ι] {x : ComplexState A t ι} {B : ℝ}
    (hx : OrbitBound x B) {g h : Matrix ι ι ℂ} (hg : g.det ≠ 0) (hsmall : ‖g⁻¹ * h - 1‖ ≤ 1/2) :
    dist (x.wire g) (x.wire h) ≤ 2 * B * ‖g⁻¹ * h - 1‖
  pair_of {a b : N} (ha : a.Maxwell) (hb : b.Maxwell) {B : ℝ}
    (ha' : DilationSpeedBound a B) (hb' : DilationSpeedBound b B)
    (hab : ShearBound a b B) (hba : ShearBound b a B) :
    OrbitBound (pair a b) (4 * B)
  pair_shear {a b : N} {B : ℝ} (h : OrbitBound (pair a b) B) : ShearBound a b B

/-- Speed laws including §G.2 comparison estimates for displacements and speeds. -/
class Speed : Prop where
  atA [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} : SpeedAt (A := A) (t := t)

/-- Even testing pairwise on distinct slots only. -/
def DifferentSlots : Prop :=
  ∀ [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {p : Pack (A := A) (t := t)}
    {B : ℝ}, Separate p B → ∀ n, ∀ q ∈ expansions p n, Separate q (16^n * B)

/-- Additional speed laws for other sections. -/
class MoreSpeed : Prop where
  atA [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} : MoreSpeedAt (A := A) (t := t)

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec

/-!
## The dual-pairing convention (§G.1)

Put complex coordinates on both wires and labels.
The pairing between them is Re of the bilinear pairing.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec
open scoped ComplexConjugate
open Matrix

variable {ι : Type}

def scatter (v : ι → ℂ) : ι × Bool → ℝ :=
  fun i ↦ if i.2 then (v i.1).im else (v i.1).re

def bar (v : ι → ℂ) : ι → ℂ := fun i ↦ conj (v i)

/-- Wire and label conventions. -/
structure PairingRules : Prop where
  coordinates (x y : ℂ) : (x * y).re = x.re * y.re - x.im * y.im
  realify_action {ι : Type} [Fintype ι] (g : Matrix ι ι ℂ) (v : ι → ℂ) :
    scatter (g *ᵥ v) = realify g *ᵥ scatter v
  transpose_dual {ι : Type} [Fintype ι] [DecidableEq ι]
      (g : Matrix ι ι ℂ) (hg : g.det ≠ 0) (v w : ι → ℂ) :
    ((g *ᵥ v) ⬝ᵥ ((g⁻¹).transpose *ᵥ w)).re = (v ⬝ᵥ w).re
  conj_action {ι : Type} [Fintype ι] (v : ι → ℂ) :
    scatter (bar v) = conjMatrix ι *ᵥ scatter v
  conj_dual {ι : Type} [Fintype ι] (v w : ι → ℂ) :
    (bar v ⬝ᵥ bar w).re = (v ⬝ᵥ w).re
  inverse [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}
      {ι : Type} [Fintype ι] [DecidableEq ι]
      (x : ComplexState A t ι) (g : Matrix ι ι ℂ) (hg : g.det ≠ 0) :
    x.wire g = x.label (g⁻¹).transpose
  dial [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Fintype ι] [DecidableEq ι]
      (x : ComplexState A t ι) (s : ℝ) :
    x.dial s = x.wire (Real.exp (-s) • 1)
  shears [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} (x : ComplexState A t Bool) (z : ℂ) :
    x.wire (upper z) = x.label (lower (-z)) ∧
    x.wire (lower z) = x.label (upper (-z)) ∧
    x.label (lower z) = x.wire (upper (-z)) ∧
    x.label (upper z) = x.wire (lower (-z))
  neg_norm (z : ℂ) : ‖-z‖ = ‖z‖

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
