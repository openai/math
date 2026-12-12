module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.QuantumWire
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.StabilizationTests
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.DiskInterpolation

/-!
# DigitWindows prices

Specifications for the base. *Arithmetic estimates*, also *p-adic Schanuel*.
Temperatures in arena units, prices raw.
Claims include:
* matched displacement with controls from GHZ readings (F1 prose),
* label / ghost bounds Lemma F.4 parts 2,3.
Here and below GHZ refers to **ordered** endpoints (§B6).

Besides the canonical statistic reading in (3), allow this generality:
split after relabeling (any balanced cut of the whole register).
AH = all the hot labels, i.e. the first factor of this split. All AH
temperatures span [l,u], and the tapped AH labels determine the statistic
up to negligible error; the other temperatures span l. This version
allows e.g. entirely different bottoms for every GHZ factor.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation CAT ComplexGL
open Filter Topology
open scoped OAI.NumberTheory.Transcendence.PeriodBounds.Alphabet

section
variable {ι : Type} {b : ChargeScale ι} {X Y : Safe b.arch}

/-- Agreement up to vanishing errors. -/
def Agree {Z : ι → Type} (f g : ∀ i, X i → Z i) : Prop :=
  Tendsto (fun i => (Nat.card {x // f i x ≠ g i x} : ℝ) / X.dim i) b.U (𝓝 0)

/-- Relation: same key. -/
abbrev Same {Z : ι → Type} (f : ∀ i, X i → Z i) : MaskRel X :=
  fun i x y => f i x = f i y

/-- Blocks with additional scalar `exp s`, possibly with different control. -/
def tinted (s : ∀ i, X i → ℂ) (g : ∀ i, X i → ComplexGL (Y i)) : Tube (X ◇ Y) :=
  Tube.blocks fun i x => wave (fun _ => s i x) * g i x

end

variable [InterpolationSystem] [Digit] {F : ThermalInput} [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
variable {X Y : Safe F.b.arch} {Z : F.ι → Type}

local notation "Raw" => Dome F.C F.Bin

/-- GHZ register [b,t]. -/
abbrev bulb (X : Safe F.b.arch) (b t : ℝ) : Raw X :=
  Dome.ghz F.C F.Bin X (F.k*b) (F.k*t)

/-- Quantum wire. -/
abbrev diagonalTap (X : Safe F.b.arch) (u : ℝ) : Raw X :=
  bulb X u u

/-- All taps in [l,u] available on all labels. -/
inductive Lit (l u : ℝ) : ∀ {X : Safe F.b.arch}, Raw X → Prop
  | bulb {X : Safe F.b.arch} (h : X.Warm) {b t} (hb : b ≤ l) (ht : u ≤ t) :
      Lit l u (bulb X b t)
  | pack {X Y : Safe F.b.arch} {x : Raw X} {y : Raw Y} :
      Lit l u x → Lit l u y → Lit l u (x ⊠ y)
  | perm {X Y : Safe F.b.arch} (e : ∀ i, X i ≃ Y i) {x : Raw X} :
      Lit l u x → Lit l u (run (AdmissibleGate.perm e) x)

/-- Common tap. -/
abbrev DigitWindows (l : ℝ) (x : Raw X) := Lit l l x

abbrev Family (F : ThermalInput) [F.Policy] :=
  ∀ {X : Safe F.b.arch}, Dome F.C F.Bin X → Prop

/-- Read f from a first factor, possibly up to errors. -/
def Emits (P Q : Family F) (x : Raw X) (f : ∀ i, X i → Z i) : Prop :=
  ∃ A B : Safe F.b.arch, ∃ e : ∀ i, A i × B i ≃ X i, ∃ a : Raw A, ∃ p : Raw B,
    P a ∧ Q p ∧ x = run (AdmissibleGate.perm e) (a ⊠ p) ∧
      ∃ d : ∀ i, A i → Z i, Agree f (fun i v => d i ((e i).symm v).1)

/-- Read from factors with a tap at u. -/
abbrev Shows (u : ℝ) : Raw X → (∀ i, X i → Z i) → Prop :=
  Emits (fun a => DigitWindows u a) (fun _ => True)

/-- Read from some GHZ factors at u; all labels have common tap at l. -/
abbrev Reads (l u : ℝ) : Raw X → (∀ i, X i → Z i) → Prop :=
  Emits (fun a => Lit l u a) (fun p => DigitWindows l p)

abbrev stackKey (F : ThermalInput) (n : ℕ) {A K : Type} [Finite A] [Nonempty A] (s : A → K)
    (i : F.ι) (v : F.page n A i) : Site F n i → K := fun j => s (v j)

/-- What it means to match this point using keys f:
units free; blocks priced by drift. If the labels have a common tap,
may also use arbitrary label scalar. -/
structure MatchedTap (x : Raw X) (f : ∀ i, X i → Z i) (y : Raw Y) : Prop where
  guards : Guards (x ⊠ y) (Same f)
  matched (g) : Through (Same f) g → Light (Tube.blocks g) →
    fare (x ⊠ y) (Tube.blocks g) ≤ peak (Tube.blocks g)
  colors (l : ℝ) (g s) : Through (Same f) g → DigitWindows l x → Light (tinted s g) →
    fare (x ⊠ y) (tinted s g) ≤ peak (tinted s g)

variable [NegligiblePermutation]

section
variable (n : ℕ) (A : Type) [Alphabet A]
local notation "PA" => F.page n A
local notation "key" => stackKey F n

/-- FlattenedChart to read f with a *quantum* key at l, while retaining a
quantum complement at u. We use the canonical compression book. -/
def press {A₁ K : Type} [Alphabet A₁] (f : A₁ → K) (l u : ℝ) :
    Raw (F.page n A₁) :=
  let P := TemperatureCalibration.book (F.sites n) f
  run (AdmissibleGate.perm (TemperatureCalibration.out P)) (diagonalTap (TemperatureCalibration.Key P) l ⊠ diagonalTap (TemperatureCalibration.Tail P) u)

structure Streams : Prop where
  -- tap hypothesis at a canonical reading
  reads {b l u} (h : b ≤ l) (k : l ≤ u) {Z₁ : Type} (f : A → Z₁) :
    Reads l u (F.meter n f b l u) (key f)
  -- compress on original list A
  pressed (l u : ℝ) {K : Type} (f : A → K) :
    Shows l (press n f l u) (key f) ∧
    dist (quantumWire F n A u) (press n f l u) =
      √2 * |u - l| * √(shannon f) * F.unit n
  -- refine on original label A
  refined {b l u} (h : b ≤ l) (k : l ≤ u)
    {K L : Type} (s : A → K) (f : A → L) :
    Shows u (F.meter n (fun a => (s a, f a)) b l u) (key f) ∧
    dist (F.meter n s b l u) (F.meter n (fun a => (s a, f a)) b l u) =
      (u - l) * √((unif A).CE f s) * F.unit n

  -- F.4 part 2, A the ghost
  ghost {A' : Safe F.b.arch} (x : Raw A') (l u : ℝ) (tap : DigitWindows l x)
    {K : Type} (f : A → K) (p : ∀ i, (A' ◇ PA) i → ℂ)
    (dep : ∀ i z v w, key f i v = key f i w → p i (z,v) = p i (z,w))
    (h : Light (bend p)) :
    fare (x ⊠ quantumWire F n A u) (bend p) ≤
      peak (bend p) + 2 * (√2 * |u - l| * √(shannon f) * F.unit n)
  -- F.4 part 3, A the label
  label {Y' : Safe F.b.arch} (w : Y'.Warm) (x : Raw PA) (l u : ℝ) (le : l ≤ u)
    {K L : Type} (s : A → K) (r : Reads l u x (key s))
    (f : A → L) (p : ∀ i, (PA ◇ Y') i → ℂ)
    (dep : ∀ i z v w, key f i v = key f i w → p i (v,z) = p i (w,z))
    (h : Light (bend p)) :
    fare (x ⊠ diagonalTap Y' u) (bend p) ≤
      peak (bend p) + 2 * ((u - l) * √((unif A).CE f s) * F.unit n)

end

variable (X)

structure Taps : Prop where
  quantum (w : X.Warm) (u : ℝ) :
    Haar (diagonalTap X u) ∧ ∀ g, Light g → fare (diagonalTap X u) g ≤ peak g
  common (l : ℝ) (x : Raw X) (t : DigitWindows l x) :
    Shows l x (fun _ v => v) ∧ FilteredBounds x ∧
      ∀ p, Light (bend p) → fare x (bend p) ≤ peak (bend p)
  contexts {Z₁ : F.ι → Type} (f : ∀ i, X i → Z₁ i) (x : Raw X) (l u : ℝ) (h : l ≤ u)
    (r : Reads l u x f) :
    DigitWindows l x ∧ Shows u x f
  control {Z₁ : F.ι → Type} (f : ∀ i, X i → Z₁ i) (x : Raw X) (u : ℝ)
    (t : Shows u x f)
    (Y' : Safe F.b.arch) (w : Y'.Warm) :
    MatchedTap x f (diagonalTap Y' u)
  diagonal {Z₁ : F.ι → Type} (f : ∀ i, X i → Z₁ i) (x : Raw X) (u : ℝ)
    (t : Shows u x f)
    (p : ∀ i, X i → ℂ) (dep : Through (Same f) p) (h : Light (bend p)) :
    fare x (bend p) ≤ peak (bend p)
  pack_Q (Y' : Safe F.b.arch) (wx : X.Warm) (wy : Y'.Warm) (u : ℝ) :
    diagonalTap X u ⊠ diagonalTap Y' u = diagonalTap (X ◇ Y') u

  -- matrix conventions
  bend_diag (p : ∀ i, X i → ℂ) (i : F.ι) :
    (bend p i).val = Matrix.diagonal (fun v => Complex.exp (p i v))
  logs (g : Tube X) (d : ∀ i, X i → ℂ) (h : ∀ i, (g i).val = Matrix.diagonal (d i)) :
    g = bend (fun i v => Complex.log (d i v))
  blocks {Y' : Safe F.b.arch} (g : ∀ i, X i → ComplexGL (Y' i)) :
    (∀ i v w, (Tube.blocks g i).val v w =
      if v.1 = w.1 then (g i v.1).val v.2 w.2 else 0) ∧
    ((∀ i z, Uni (g i z)) → ∀ i, Uni (Tube.blocks g i)) ∧
    (∀ s i v w, (tinted s g i).val v w = Complex.exp (s i v.1) * (Tube.blocks g i).val v w)

def MatchedTapLaws : Prop :=
  ∀ [InterpolationSystem] [NegligiblePermutation] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)],
    (∀ X, Taps (F := F) X) ∧
      ∀ n A [Alphabet A], Streams (F := F) n A

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
