module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.MatrixModification

/-!
# Patching by elementary matrices

Specifications augmenting ThetaModification:

* `Buttons`: entire interpolation on half-lattice, including explicit
  cotangent formula
* `UnitaryFactorizations`: prescriptions and patching for half-lattice singularities
* `UniformMatrixPatching`: price estimates validating the patch, including use over disks

 These are especially to track the actual
matrix corrections numbered in prose *p-adic Schanuel* appendix, *Arithmetic estimates* §F11.
-/

@[expose] public section
noncomputable section

open Metric Set Filter
open scoped Matrix Topology UpperHalfPlane Real

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open OAI.Analysis.Harmonic MeasureTheory
open scoped BigOperators Matrix.Norms.Elementwise

/-! ## Selector functions -/

abbrev Cell := Plane Bool

def seeds (τ : ℍ) : Set ℂ := range fun v => Z τ (inc v) / 2

def root (τ : ℍ) (a : Cell) : ℂ := Z τ (fun i => (a i).toNat / 2)

def seed (τ : ℍ) (a : Cell) : Set ℂ :=
  range fun v => root τ a + Z τ (inc v)

def shell (τ : ℍ) (z : ℂ) : ℂ := theta τ (2*z)

def stalk (τ : ℍ) (a : Cell) (n : ℤ) : ℂ := root τ a + τ*n

structure Selector (τ : ℍ) (a : Cell) (F : ℂ → ℂ) (D : ℝ) : Prop where
  entire : Differentiable ℂ F
  values (b : Cell) {z} (hz : z ∈ seed τ b) : F z = if a = b then 1 else 0
  growth (z) : ‖F z‖ ≤ Real.exp (D * (1 + ‖z‖^2))

def whistle (τ : ℍ) (z t : ℂ) : ℂ :=
  π * Complex.cot (π * (z-t)) / deriv (shell τ) t

class Buttons : Prop where
  closed (τ) : IsClosed (seeds τ)
  cells (τ z) : z ∈ seeds τ ↔ ∃ a, z ∈ seed τ a
  closed_seed (τ a) : IsClosed (seed τ a)
  distinct {τ z a b} : z ∈ seed τ a → z ∈ seed τ b → a = b
  root_mem (τ a) : root τ a ∈ seed τ a
  labels (τ a z) : z ∈ seed τ a ↔ ∃ n, ∃ m : ℤ, z = stalk τ a n + m
  stalk_mem (τ a n) : stalk τ a n ∈ seed τ a
  stalk_rep {τ a n n' m} : stalk τ a n = stalk τ a n' + (m:ℤ) → n = n'
  shell_entire (τ) : Differentiable ℂ (shell τ)
  shell_period (τ) : Function.Periodic (shell τ) 1
  shell_zero (τ z) : shell τ z = 0 ↔ z ∈ seeds τ
  shell_simple {τ z} : z ∈ seeds τ → deriv (shell τ) z ≠ 0
  whistle_period (τ z t) (m : ℤ) : whistle τ z (t+m) = whistle τ z t
  explicit (K : Set ℍ) (hK : IsCompact K) :
    ∃ D, 32 ≤ D ∧ ∀ τ ∈ K, ∀ a,
      ∃ F, Selector τ a F D ∧
        ∀ z ∉ seed τ a,
          (∀ n, Complex.sin (π * (z - stalk τ a n)) ≠ 0) ∧
          Summable (fun n => whistle τ z (stalk τ a n)) ∧
          F z = shell τ z * ∑' n, whistle τ z (stalk τ a n)
  decay (K : Set ℍ) (hK : IsCompact K) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ τ ∈ K, ∀ t ∈ seeds τ,
      ‖deriv (shell τ) t‖⁻¹ ≤ C * Real.exp (-c * t.im^2)
  normal (K : Set ℍ) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∃ u, Summable u ∧ ∀ τ ∈ K, ∀ a z, ε ≤ infDist z (seed τ a) →
      ∀ n, ‖whistle τ z (stalk τ a n)‖ ≤ u n

/-! ## Elementary stitches -/

structure Dye (I : Type) where
  i : Bool
  j : Bool
  edge : i ≠ j
  c : I → ℂ

def Dye.paint {I} (d : Dye I) (p : I) (x : ℂ := 1) :=
  Matrix.transvection d.i d.j (d.c p * x)

def SpecialUnitaryBlock (V : Mat Bool) : Prop := V ∈ unitary (Mat Bool) ∧ V.det = 1

namespace Level
variable (l : Level)

def old (τ : ℍ) (w : l.Half) (p : l.A) (z : ℂ) : Mat Bool :=
  if p = 0 then 1 else Matrix.of (rawZ τ z (w.val p))

/-- Cleared block for p ≠ 0. -/
def cleared (τ : ℍ) (w : l.Half) (p : l.A) (z : ℂ) : Mat Bool :=
  let v := w.val p
  Matrix.of fun σ j =>
    e (2 * sign σ * v true * z + v true * Z τ v) *
    (ModularForm.eta τ * even τ (z + sign σ * Z τ v) j)

def basket (G : l.A → ℂ → Mat Bool) (ζ : l.F → ℂ) : l.Cloud :=
  fun f => l.wave * ctrl (fun p => G p (ζ f))

structure Stitch extends Dye l.A where
  cell : Cell
  /-- Selector index; these can even just be the positions in the word. -/
  num : ℕ

variable {l}

def mix (L : List l.Stitch) (p : l.A) (a : Cell) : Mat Bool :=
  ((L.filter (·.cell = a)).map (fun s => s.paint p)).prod

def meld (L : List l.Stitch) (p : l.A) (F : Cell → ℕ → ℂ → ℂ) (z : ℂ) : Mat Bool :=
  (L.map (fun s => s.paint p (F s.cell s.num z))).prod

structure AdmitsBlockPatch (τ : ℍ) (w : l.Half) (V : l.A → Cell → Mat Bool) : Prop where
  bit (p a) : SpecialUnitaryBlock (V p a)
  zero (a) : V 0 a = 1
  ker {p} (hp : p ≠ 0) (a i) : (l.cleared τ w p (root τ a) * V p a) i false = 0

structure Patch (τ : ℍ) (w : l.Half) (D : ℝ)
    (L : List l.Stitch) (F : Cell → ℕ → ℂ → ℂ) : Prop where
  length : L.length ≤ D
  bounds (s) (hs : s ∈ L) (p) : ‖s.c p‖ ≤ D
  zero (s) (hs : s ∈ L) : s.c 0 = 0
  spin : AdmitsBlockPatch τ w (mix L)
  select (s) (hs : s ∈ L) : Selector τ s.cell (F s.cell s.num) D

/-- Output of surgery. -/
structure Patched (τ : ℍ) (w : l.Half) (L : List l.Stitch) (F : Cell → ℕ → ℂ → ℂ)
    (G : l.A → ℂ → Mat Bool) : Prop where
  silk (p) : Differentiable ℂ (meld L p F)
  det (p z) : (meld L p F z).det = 1
  node (p a) {z} : z ∈ seed τ a → meld L p F z = mix L p a
  entire (p) : Differentiable ℂ (G p)
  inverse (p) : Differentiable ℂ (fun z => (G p z)⁻¹)
  unit (p z) : IsUnit (G p z)
  zero (z) : G 0 z = 1
  split {p} (hp : p ≠ 0) (z) :
    l.cleared τ w p z * meld L p F z =
      G p z * Matrix.diagonal (fun i => if i then 1 else shell τ z)

/-! A fixed-shape elementary word used to make the patch. -/

abbrev Sample := {V : Mat Bool // SpecialUnitaryBlock V}

structure Palette (ds : List (Dye Sample)) : Prop where
  length : ds.length ≤ 8
  coeff (d) (m : d ∈ ds) (v) : ‖d.c v‖ ≤ 8 ∧ (v.val = 1 → d.c v = 0)
  word (v) : (ds.map (fun d => d.paint v)).prod = v.val

variable {τ : ℍ} {w : l.Half} {V : l.A → Cell → Mat Bool}

def AdmitsBlockPatch.patchOnSample (h : AdmitsBlockPatch τ w V) (a : Cell) (d : Dye Sample) : l.Stitch :=
  ⟨{ d with c := fun p => d.c ⟨_,h.bit p a⟩ }, a, 0⟩

def AdmitsBlockPatch.pattern (h : AdmitsBlockPatch τ w V) (ds : List (Dye Sample)) : List l.Stitch :=
  let L := Finset.univ.toList.flatMap (fun a => ds.map (h.patchOnSample a))
  L.zipIdx.map fun p => { p.1 with num := p.2 }

end Level
open Level

class UnitaryFactorizations : Prop where
  /-- One fixed list shape for all special unitaries -/
  elementary : ∃ ds, Palette ds
  old (τ) (l : Level) (w p v) : l.old τ w p (Z τ v) = l.block w τ v p
  clear (τ) (l : Level) (w) {p : l.A} (hp : p ≠ 0) :
    let H := l.cleared τ w p
    Differentiable ℂ H ∧
    (∀ z, theta τ z ≠ 0 → H z = theta τ z ^ 2 • l.old τ w p z) ∧
    (∀ z, (H z).det = 0 ↔ z ∈ seeds τ) ∧
    (∀ z ∈ seeds τ, deriv (fun t => (H t).det) z ≠ 0 ∧ H z ≠ 0) ∧
    (∀ a, ∀ z ∈ seed τ a, ∀ x, H z *ᵥ x = 0 ↔ H (root τ a) *ᵥ x = 0)

  dyable (τ) (l : Level) (w : l.Half) : ∃ V, AdmitsBlockPatch τ w V
  patch {τ} {l : Level} {w : l.Half} {V} (h : AdmitsBlockPatch τ w V)
    {ds} (palette : Palette ds) {D : ℝ} (hD : 32 ≤ D) :
    let L := h.pattern ds
    L.map (·.num) = List.range L.length ∧ mix L = V ∧
      ∀ F, (∀ s ∈ L, Selector τ s.cell (F s.cell s.num) D) → Patch τ w D L F
  works {τ} {l : Level} {w : l.Half} {D L F} (h : Patch τ w D L F) :
    ∃ G, Patched τ w L F G

/-! ## Prices -/

def load (τ : ℍ) (z : ℂ) : ℝ :=
  1 + ‖z‖^2 + max 0 (Real.log (infDist z (seeds τ))⁻¹)

namespace Level

variable (l : Level)

/-- Frequency-zero test applied to a bit diagonal -/
def test (d : l.F → Bool → ℂ) : l.Cloud :=
  fun f => Matrix.diagonal (fun (p,j) => if p = 0 then 1 else d f j)

def starter (τ : ℍ) (ζ : l.F → ℂ) (f : l.F) (_ : Bool) : ℂ := theta τ (ζ f) ^ 2
def hem (τ : ℍ) (ζ : l.F → ℂ) (f : l.F) (j : Bool) : ℂ :=
  if j then 1 else (shell τ (ζ f))⁻¹

def pin (F : Cell → ℕ → ℂ → ℂ) (ζ : l.F → ℂ) (s : l.Stitch) : l.Cloud :=
  fun f => ctrl (fun p => s.paint p (F s.cell s.num (ζ f)))

def pressure (τ : ℍ) (ζ : l.F → ℂ) (k C : ℝ) : ℝ :=
  C + C * Real.sqrt (𝔼 f, (load τ (ζ f)) ^ 2) / k

structure Test (d : l.F → Bool → ℂ) (k price : ℝ) : Prop where
  ne (f j) : d f j ≠ 0
  bound (j) : (𝔼 f, (Real.log ‖d f j‖)^2) ≤ (price*k)^2
  unit : IsUnit (l.test d)

structure Tags (τ : ℍ) (w : l.Half) (D : ℝ) (L : List l.Stitch)
    (F : Cell → ℕ → ℂ → ℂ) (G : l.A → ℂ → Mat Bool) (ζ : l.F → ℂ)
    (k C price : ℝ) : Prop where
  morph : l.Morph k C price (l.basket (l.old τ w) ζ) (l.basket G ζ)
  actual :
    l.basket G ζ =
      l.basket (l.old τ w) ζ *
        l.test (l.starter τ ζ) * (L.map (l.pin F ζ)).prod * l.test (l.hem τ ζ)
  tests (d : l.F → Bool → ℂ) (h : d = l.starter τ ζ ∨ d = l.hem τ ζ) :
    l.Test d k price ∧
    ∀ f j, |Real.log ‖d f j‖| ≤ C * load τ (ζ f)
  shear (s) (h : s ∈ L) :
    let a := fun f => (D : ℂ) * F s.cell s.num (ζ f)
    let shear := fun f => Matrix.transvection s.i s.j (a f)
    (∀ p, ‖s.c p / D‖ ≤ 1) ∧
    l.pin F ζ s = (fun f => ctrl (fun p => Matrix.transvection s.i s.j (s.c p / D * a f))) ∧
    IsUnit (l.pin F ζ s) ∧
    Tab shear ((price*k)^2) ∧
    ∀ f, ∃ r, Receipt (shear f) r ∧ ∀ i, |r i| ≤ C * load τ (ζ f)

def relative (τ : ℍ) (β : Plane ℝ) (w : l.Half) (p) (δ) :=
  (l.old τ w p (Z τ β))⁻¹ * l.old τ w p (Z τ β + δ)

def warm (τ : ℍ) (β : Plane ℝ) (w : l.Half) :=
  l.wave * ctrl (fun p => l.old τ w p (Z τ β))

/-- Perturbation of the hot block, with scalar correction. -/
structure Fringe (τ : ℍ) (β : Plane ℝ) (w : l.Half) (C : ℝ) where
  sq : ℂ → ℂ
  m : l.A → ℂ → Mat Bool
  branch : DifferentiableOn ℂ sq (ball 0 C⁻¹)
  nz (δ) : δ ∈ ball 0 C⁻¹ → sq δ ≠ 0
  root : sq 0 = 1
  sq_bound (δ) : δ ∈ ball 0 C⁻¹ → ‖sq δ‖ ≤ C
  white {p} (h : p ≠ 0) {δ} (hδ : δ ∈ ball 0 C⁻¹) :
    sq δ ^ 2 = (l.relative τ β w p δ).det
  rel (p δ) (hδ : δ ∈ ball 0 C⁻¹) :
    l.relative τ β w p δ = (if p = 0 then 1 else sq δ) • (m p δ)
  small (p) : m p 0 = 1 ∧ DifferentiableOn ℂ (m p) (ball 0 C⁻¹) ∧
    ∀ z ∈ ball 0 C⁻¹, (m p z).det = 1 ∧ ∀ i j, ‖m p z i j‖ ≤ C
  hot : Bill (l.warm τ β w) (C^2)
  success (n : l.F → Plane ℤ) (ζ : l.F → ℂ) (k : ℝ)
      (hk : 1 ≤ k) (hr : holeRadius 2 k < C⁻¹)
      (h : ∀ f, dist (ζ f) (knotPoint τ β (n f)) ≤ holeRadius 2 k) :
    let δ := fun f => ζ f - knotPoint τ β (n f)
    let d := fun f (_ : Bool) => sq (δ f)
    l.basket (l.old τ w) ζ =
      l.slide n * (fun _ => l.warm τ β w) *
        l.test d * (fun f => ctrl (fun p => m p (δ f))) ∧
    l.Test d k C ∧
    l.Morph k C C (l.slide n) (l.basket (l.old τ w) ζ) ∧
    (∀ f, ζ f ∉ seeds τ)

end Level

/-! ## Usage over voyage disks -/

local notation "𝔻" => ball (0:ℂ) 1

class UniformMatrixPatching : Prop where
  stand (K : Set ℍ) (hK : IsCompact K) (D : ℝ) (hD : 1 ≤ D) :
    ∃ C, 1 ≤ C ∧
      ∀ τ ∈ K, ∀ (l : Level) {w : l.Half} {L F G}, Patch τ w D L F → Patched τ w L F G →
      ∀ ζ, (∀ f, ζ f ∉ seeds τ) → ∀ k, 1 ≤ k →
        l.Tags τ w D L F G ζ k C (l.pressure τ ζ k C)

  fringe (K : Set ℍ) (hK : IsCompact K)
      (B : Set (Plane ℝ)) (hB : IsCompact B) (hβ : ∀ β ∈ B, (2:ℝ) • β ∉ range inc) :
    ∃ C, 1 ≤ C ∧ (∀ᶠ k in atTop, holeRadius 2 k < C⁻¹) ∧
      ∀ τ ∈ K, ∀ β ∈ B, ∀ (l : Level) (w : l.Half), Nonempty (l.Fringe τ β w C)

  translate (l : Level) (τ : ℍ) (w : l.Half) (ζ : l.F → ℂ) (n : l.F → Plane ℤ) :
    l.basket (l.old τ w) (fun f => ζ f + Z τ (inc (n f))) =
      l.slide n * l.basket (l.old τ w) ζ

  starts (l : Level) (τ b w) :
    l.basket (l.old τ w) (l.starts b τ) = l.gate b w τ ∧
    ∀ f, l.starts b τ f ∉ seeds τ

  /-- The scene of ThetaModification, with actual modified gates.
  A is a requested constant for the cost function (e.g. take that from `stand`). -/
  usage (K : Set ℍ) (hK : IsCompact K)
      (B : Set (Plane ℝ)) (hB : IsCompact B) (hβ : ∀ β ∈ B, (2:ℝ) • β ∉ range inc)
      (D : ℝ) (hD : 1 ≤ D) (A : ℝ) (hA : 1 ≤ A) :
    ∃ C, 1 ≤ C ∧
      ∀ᶠ k in atTop, ∀ l : Level, ∀ᶠ R in atTop, ∀ τ ∈ K, ∀ β ∈ B, ∀ (b : Frame)
        {w : l.Half} {L F G}, Patch τ w D L F → Patched τ w L F G →
        ∀ v : Voyage τ β k R (l.starts b τ),
        let u := l.basket G ∘ v.ship
        let a := l.basket G ∘ v.last
        ∃ (s : Set l.Cloud) (p : Circle → ℝ),
          l.basket G (l.starts b τ) = u 0 ∧
          l.pressure τ (l.starts b τ) k A ≤ C ∧
          (∀ z ∈ v.hit, l.pressure τ (v.last z) k A ≤ p z) ∧
          DifferentiableOn ℂ u 𝔻 ∧ Trace u a ∧
          IsCompact s ∧ MapsTo u 𝔻 s ∧ (range a ⊆ s) ∧ (∀ g ∈ s, IsUnit g) ∧
          Integrable p OAI.Analysis.Harmonic.circleMeasure ∧ (∫ z, p z ∂OAI.Analysis.Harmonic.circleMeasure) ≤ C ∧
          l.Morph k C C (l.gate b w τ) (u 0) ∧
          ∀ z, l.Morph k C (p z) (l.slide (v.knot z)) (a z)

/-- Matrix surgery including explicit parameters. -/
def MatrixPatching : Prop := Buttons ∧ UnitaryFactorizations ∧ UniformMatrixPatching

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
