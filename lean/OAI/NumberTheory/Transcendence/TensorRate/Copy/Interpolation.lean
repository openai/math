module

public import OAI.NumberTheory.Transcendence.TensorRate.Copy.Bounds

/-!
# Operational details of moving and copying

Including more explicit supply certificates. In particular for
the interpolation operation by local maps, we can use integral
local maps. Even branch-by-branch and with any endpoint choice:
one tensor to act on all endpoint inputs of that alternative, by
contracting against them, with an average charge estimate measuring
the needed resources (wires).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.TensorRate.Copy

open Tensor OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open scoped Classical

namespace Interpolation

variable {E K X Y J Ω : Type}

/-! ## Interpolation -/

/-- Labels with at most two ports. -/
def TwoPort (w : Bundle E) : Prop := ∀ j, Nat.card (w.P j) ≤ 2

/-- Act on an input with an integral kernel (one branch). -/
def act [Field K] [Fintype X] (f : Y → X → ℤ) (v : X → K) (y : Y) : K :=
  ∑ x, (f y x : K) * v x

/-- Stack the branches. -/
def stack [Fintype J] (f : J → Y → X → ℤ) (sel : J → Ω)
    (y : Y) (e : Ω) (x : X) : ℤ :=
  ∑ j, if sel j = e then f j y x else 0

section
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E]
  [Fintype X] [Fintype J] [Fintype Ω]
variable (s : Finset E) (cap : ℕ) (err : ℝ) (μ : Ω → ℝ)
  (L : Layout E X) (src : Ω → Layout E X)
  (r : Bundle E) (f : J → X × r.Index → X → ℤ)
  (w : J → Ω → Bundle E)

/-- Interpolation resources. Kernel supply: obtain the integral
kernel itself by local restriction (`Res`), so action is contraction. -/
structure KernelBounds : Prop where
  returned : Returned s cap r
  ports : TwoPort r
  size : bits J ≤ err
  unity (y x) : ∑ j, f j y x = if x = y.1 then r.Y ℤ y.2 else 0
  bound (y) : ∑ j, ∑ x, ‖f j y x‖ ≤ 2 ^ cap
  supply (j e) :
    (w j e).On s ∧ TwoPort (w j e) ∧
      (w j e).layout.Res ((w j e).Y ℤ)
        ((L.prod r.layout).prod (src e)) (Function.uncurry (f j))
  average (j) :
    W s * bits J + ∑ e, μ e * (w j e).charge W ≤ err + r.charge W

variable (K) [RCLike K]

/-- Also the resulting operators and cost. -/
structure KernelCost : Prop extends KernelBounds s cap err μ L src r f w where
  stack_mass (sel : J → Ω) (y) : mass (stack f sel y) ≤ 2 ^ cap
  identity (sel : J → Ω) (x) : mix (stack f sel) (fun _ => x) = tmul x (r.Y K)
  expand (sel) (x : Ω → X → K) : mix (stack f sel) x = ∑ j, act (f j) (x (sel j))
  choose (c : Ω → ℝ) :
    ∃ sel : J → Ω,
      (∀ j, W s * bits J + c (sel j) + (w j (sel j)).charge W ≤
        (∑ e, μ e * c e) + err + r.charge W) ∧
      ∀ (p : Price K E), distortion W s p = 1 →
      ∀ (x : Ω → X → K) (u : ℝ),
        (∀ e, Fits p (tensorObj (src e) (x e)) (c e + u)) →
        Fits p (tensorObj (L.prod r.layout) (mix (stack f sel) x))
          ((∑ e, μ e * c e) + u + err + r.charge W)

end

/-- Interpolation theorem. -/
def InterpolationBound (K E : Type) [RCLike K] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] : Prop :=
  ∀ (s : Finset E) (I : Type) [Fintype I] (R ε : ℝ), 0 < ε →
    ∃ C n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (D : I → Type) [∀ i, Fintype (D i)], (∑ i, bits (D i)) ≤ R * n →
    ∀ (Ω : Type) [Fintype Ω] (choice : Ω → I → Bool)
      (μ : Ω → ℝ), (∀ e, 0 ≤ μ e) → (∑ e, μ e) = 1 →
    ∀ a b : I → E,
    let t i := ∑ e, if choice e i then μ e else 0
    let z i := (1 - t i) • a i + t i • b i
    let loc e i := if choice e i then b i else a i
    let X := ∀ i, D i
    (∀ i, a i ∈ s ∧ b i ∈ s ∧ z i ∈ s) →
    ∃ (r : Bundle E) (J : Type) (_ : Fintype J) (_ : Nonempty J)
      (f : J → X × r.Index → X → ℤ) (w : J → Ω → Bundle E),
      KernelCost K s (C*n) (ε*n) μ (legs D z) (fun e => legs D (loc e)) r f w

/-! ## Copying -/

/-- Place a leg at y and also append catalyst legs. -/
abbrev output (L : Layout E X) (y : E) (J : Type) (r : Bundle E) :=
  (L.prod (Layout.atom y J)).prod r.layout

/-- Table specifying a mask given readings. -/
abbrev Lookup (a : Finset E) (J : Type) (r : Bundle E) :=
  ((a → J) × J) × r.Index → Bool

def mask {a : Finset E} {r : Bundle E} (q : Lookup a J r)
    (g : a → X → J) (v : (X × J) × r.Index) : Bool :=
  q (((fun i => g i v.1.1), v.1.2), v.2)

abbrev stations (a : Finset E) (D : Type) :=
  Layout.shared ((↑) : a → E) D

section
variable (K) [RCLike K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E]
variable (s a : Finset E) (y : E) (cap err : ℝ)
  (j : X → J) (r : Bundle E) (q : Lookup a J r)
  (D : Type)

/-- Copying resources. The mask itself is a local restriction of
a single shared label on `insert y a`, with readings as legs
(so it needn't depend on original indices by any other pathway). -/
structure MaskBounds : Prop where
  returned : Returned s cap r
  at_readers (i) : r.ends i = a
  good (x d k) :
    q (((fun _ => j x),d),k) = true ↔ d = j x ∧ r.Agree k
  sparse (v) : q v = true → v.1.2 ∈ Set.range j
  supply :
    (stations (insert y a) D).Res (shared _ D K) (output (stations a J) y J r)
      (fun v => if q v then 1 else 0)
  charge :
    W (insert y a) * bits D ≤
      (W (insert y a) - W a) * bits J + err + r.charge W
  local_case (h : y ∈ a) :
    IsEmpty r.J ∧ Subsingleton D ∧
      ∀ v, q v = true ↔ v.1.2 = v.1.1 ⟨y, h⟩ ∧ v.1.2 ∈ Set.range j
  wire_case : a.card = 1 → IsEmpty r.J ∧ Nat.card D ≤ Nat.card J

variable [Fintype X] [Fintype J]

/-- With the resulting cost bounds for the operator. -/
structure MaskCost : Prop extends MaskBounds K s a y cap err j r q D where
  size (g : a → X → J) : bits {v // mask q g v = true} ≤ 2 * bits X + bits r.Index
  identity (g : a → X → J) (x : X → K) (read : ∀ i : a, ∀ v, x v ≠ 0 → g i v = j v) :
    masked (mask q g) x = tmul (copied j x) (r.Y K)
  cost (L : Layout E X) (g : a → X → J) (hg : ∀ i : a, L.At i (g i))
      (x : X → K) (c : ℝ) (h : Cost W s (tensorObj L x) c) :
    Cost W s (tensorObj (output L y J r) (masked (mask q g) x)) (c + W (insert y a) * bits D)

end

def CopyAtSite (K : Type) [RCLike K] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    (s a : Finset E) (y : E) (limit cap err : ℝ) : Prop :=
  ∀ (X J : Type) [Fintype X] [Fintype J] [Nonempty J],
    min (bits X) (bits J) ≤ limit →
    ∀ (j : X → J), ∃ (r : Bundle E) (q : Lookup a J r)
      (D : Type) (_ : Fintype D) (_ : Nonempty D),
      MaskCost K s a y cap err j r q D

/-- Copying theorem. -/
def CopyBound (K E : Type) [RCLike K] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] : Prop :=
  ∀ (s : Finset E) (R ε : ℝ), 0 < ε →
    ∃ C n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (a : Finset E), a.Nonempty → a ⊆ s → ∀ y ∈ s,
      CopyAtSite K s a y (R*n) (C*(n:ℝ)) (ε*n)

/-- Extract a reading at a site whenever the label is determined
there on the relevant inputs. -/
def Readable : Prop :=
  ∀ (S X J : Type) (L : Layout S X) (i : S) (z : J) (P : X → J → Prop),
    (∀ x y j k, P x j → P y k → L.rel i x y → j = k) →
    ∃ g, L.At i g ∧ (∀ x j, P x j → g x = j) ∧
      (∀ y, (∀ x j, P x j → ¬ L.rel i x y) → g y = z)

/-- Zero-test expansion, including a separated version. -/
structure Detector : Prop where
  stencil (K : Type) [Field K] (r : ℕ) (z : Fin (2*r+1) → K)
      (inj : Function.Injective z) (nz : ∀ i, z i ≠ 0) :
    ∃ a : Fin (2*r+1) → K, ∀ t : ℤ, |t| ≤ r →
      ∑ i, a i * z i ^ t = if t = 0 then 1 else 0
  separate (K : Type) [Field K] [Infinite K]
      (I : Type) [Fintype I] [Nonempty I] (r : ℕ) :
    ∃ f : Fin (2*r+1) → I → ℤ → K, ∀ x : I → ℤ, |∑ i, x i| ≤ r →
       ∑ j, ∏ i, f j i (x i) = if ∑ i, x i = 0 then 1 else 0

end Interpolation
open Interpolation

/-- Interpolation, operational certificate. -/
def MixOp : Prop :=
  ∀ (K E : Type) [RCLike K] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E], InterpolationBound K E

/-- Copying, operational certificate. -/
structure CopyOp : Prop where
  copy (K E : Type) [RCLike K] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] : CopyBound K E
  read : Readable
  detector : Detector

end OAI.NumberTheory.Transcendence.TensorRate.Copy
