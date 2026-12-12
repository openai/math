module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.ListPrices
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.PairingEstimate
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.OriginalSpaces

/-!
# Prices in D2

*Arithmetic estimates* §§F1–3 also *p-adic Schanuel*.
The F1 one-site action explanation, lifted tap and F.4 prices,
and additional backing including scaling and pairing.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation ComplexGL Shear Filter Topology
open scoped OAI.NumberTheory.Transcendence.PeriodBounds.Alphabet

variable [OriginalSpaceLaws] [Digit] {F : ThermalInput} [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
variable {m : ℕ} {X Y : Track F}

local notation "Raw" => Dome F.C F.Bin

/-- Predicate lifted to the pointed system. -/
def Up (c : Cart m X) (x : F.room c.reel) (P : ∀ j, Raw (X j) → Prop) :=
  ∃ a, c.Load a x ∧ ∀ᶠ j in (F.u : Filter F.J), P j (a j)

def Ice (c : Cart m X) (x : F.room c.reel) (t : ℝ) :=
  (∀ j, (X j).Warm) ∧ c.Load (fun _ => diagonalTap _ t) x

abbrev TapUp (c : Cart m X) (x : F.room c.reel) (l : ℝ) :=
  Up c x (fun _ => DigitWindows l)

/-- Price in stabilized units. -/
def Ceiling (p : FourierGates X) (m : ℕ) (r : ℝ) : Prop :=
  (∀ j, Light (p j)) ∧
  ∀ ε > 0, ∀ᶠ j in (F.u : Filter F.J), peak (p j) / F.unit m ≤ r + ε

structure QuantumGatePrice (c : Cart m X) (x : F.room c.reel) : Prop where
  unitary (g : FourierGates X) (h : ∀ j i, Uni (g j i)) : c.Deal x g 0
  matched (g : FourierGates X) (r : ℝ) : Ceiling g m r → c.Deal x g r

structure LiftedTap (c : Cart m X) (x : F.room c.reel)
    {Z : F.J → F.ι → Type} (f : ∀ j i, X j i → Z j i) (t : ℝ)
    (d : Cart m Y) (y : F.room d.reel) : Prop where
  unitary (g : ∀ j i, X j i → ComplexGL (Y j i))
    (hg : ∀ j, Through (Same (f j)) (g j))
    (h : ∀ j i v, Uni (g j i v)) :
    (c.pair d).Deal (x ⊠ y) (fun j => Tube.blocks (g j)) 0
  matched (g : ∀ j i, X j i → ComplexGL (Y j i))
    (hg : ∀ j, Through (Same (f j)) (g j))
    (r : ℝ) :
    Ceiling (X := fun j => X j ◇ Y j) (fun j => Tube.blocks (g j)) m r →
    (c.pair d).Deal (x ⊠ y) (fun j => Tube.blocks (g j)) r
  colors (l : ℝ) (joint : Up c x fun j a => Shows t a (f j) ∧ DigitWindows l a)
    (g : ∀ j i, X j i → ComplexGL (Y j i))
    (hg : ∀ j, Through (Same (f j)) (g j)) (p : ∀ j i, X j i → ℂ) (r : ℝ) :
    Ceiling (X := fun j => X j ◇ Y j) (fun j => tinted (p j) (g j)) m r →
    (c.pair d).Deal (x ⊠ y) (fun j => tinted (p j) (g j)) r

variable (F) in
structure FourierGateBounds : Prop where
  zero {m : ℕ} {X : Track F} (p : FourierGates X) (h : ∀ j i, Uni (p j i)) : Ceiling p m 0
  quantum {m : ℕ} {X : Track F} (c : Cart m X) (x) (t) (i : Ice c x t) :
    QuantumGatePrice c x
  showId {m : ℕ} {X : Track F} (c : Cart m X) (x) (l) (tap : TapUp c x l) :
    Up c x (fun _ a => Shows l a (fun _ v => v))
  diagonal {m : ℕ} {X : Track F} (c : Cart m X) (x)
    {Z : F.J → F.ι → Type} (f : ∀ j i, X j i → Z j i)
    (t) (h : Up c x fun j a => Shows t a (f j))
    (p : ∀ j i, X j i → ℂ) (dep : ∀ j, Through (Same (f j)) (p j)) (r : ℝ) :
    Ceiling (X := X) (fun j => bend (p j)) m r → c.Deal x (fun j => bend (p j)) r
  matched {m : ℕ} {X Y : Track F} (c : Cart m X) (x)
    {Z : F.J → F.ι → Type} (f : ∀ j i, X j i → Z j i)
    (t) (h : Up c x fun j a => Shows t a (f j))
    (d : Cart m Y) (y) (i : Ice d y t) :
    LiftedTap c x f t d y

variable (F)

abbrev Page (n : ℕ) (A : Type) [Finite A] [Nonempty A] : Track F := fun _ => F.page n A

abbrev RegisterList (m n : ℕ) (A : Type) [Finite A] [Nonempty A] := Cart m (Page F n A)

def tilt (m n : ℕ) := F.unit n / F.unit m

section
variable (m n : ℕ) (A : Type) [Alphabet A]

local notation "PA" => F.page n A

structure ThermalGatePrices : Prop where
  ghost {X : Track F} (c : Cart m X) (x) (l) (tap : TapUp c x l)
    (d : RegisterList F m n A) (y) (u) (i : Ice d y u)
    {K : Type} (f : A → K) (p : ∀ j i, (X j ◇ PA) i → ℂ)
    (dep : ∀ j i z v w, stackKey F n f i v = stackKey F n f i w → p j i (z,v) = p j i (z,w))
    (r : ℝ) :
    Ceiling (X := fun j => X j ◇ PA) (fun j => bend (p j)) m r →
    (c.pair d).Deal (x ⊠ y) (fun j => bend (p j))
      (r + 2 * (√2 * |u-l| * √(shannon f) * tilt F m n))

  label {Y : Track F} (d : Cart m Y) (y) (l u) (i : Ice d y u) (h : l ≤ u)
    (c : RegisterList F m n A) (x)
    {K L : Type} (s : A → K) (rd : Up c x fun _ a => Reads l u a (stackKey F n s))
    (f : A → L) (p : ∀ j i, (PA ◇ Y j) i → ℂ)
    (dep : ∀ j i z v w, stackKey F n f i v = stackKey F n f i w → p j i (v,z) = p j i (w,z))
    (r : ℝ) :
    Ceiling (X := fun j => PA ◇ Y j) (fun j => bend (p j)) m r →
    (c.pair d).Deal (x ⊠ y) (fun j => bend (p j))
      (r + 2 * ((u-l) * √((unif A).CE f s) * tilt F m n))
  pressExists (d : RegisterList F m n A) (y) (l u) (i : Ice d y u)
    {K : Type} (f : A → K) :
    ∃ z, d.Load (fun _ => press n f l u) z ∧
      dist y z = √2 * |u-l| * √(shannon f) * tilt F m n

end

variable {F}

section
variable (F) (A : Type) [Alphabet A]

abbrev ShowsReading (m n : ℕ) (c : RegisterList F m n A) (x : F.room c.reel)
    {K : Type} (f : A → K) (l u : ℝ) :=
  Up c x fun _ a => Reads l u a (stackKey F n f)

abbrev chair (l u : ℝ) {K : Type} (f : A → K) := F.R.embed (CuspComparison.reread F.A l u f)

structure ReadingScaleBounds : Prop where
  taps (m n : ℕ) (c : RegisterList F m n A) (x)
    {K : Type} (f : A → K) (l u : ℝ) (h : l ≤ u)
    (rd : ShowsReading F A m n c x f l u) :
    Up c x (fun _ a => Shows u a (stackKey F n f) ∧ DigitWindows l a) ∧ TapUp c x l
  readLoad (n : ℕ) {K : Type} (f : A → K) (l u : ℝ) (h : l ≤ u) :
    (black F n A).Load (fun j => F.meter n f (F.bottom j) l u) (chair F A l u f)
  reads (n : ℕ) {K : Type} (f : A → K) (l u : ℝ) (h : l ≤ u) :
    ShowsReading F A n n (black F n A) (chair F A l u f) f l u
  late (m d : ℕ) (hd : d ≤ m) {K : Type} (f : A → K) (l u : ℝ) (h : l ≤ u) :
    ShowsReading F A m (m-d) (lateBlack F m A d hd) (Reel.pause d (chair F A l u f)) f l u

end

variable (F)

structure QuantumScaleBounds (Q : Type) [Finite Q] [Nonempty Q] : Prop where
  tap {m n : ℕ} (d : RegisterList F m n Q) (y) (u) (iy : Ice d y u) : TapUp d y u
  snow [F.Admit Q] (m : ℕ) (u) : Ice (white F m Q) (frost F Q u) u
  late [F.Admit Q] (m d : ℕ) (hd : d ≤ m) (u) :
    Ice (lateWhite F m Q d hd) (Reel.pause d (frost F Q u)) u
  beam [F.Admit Q] (m : ℕ) (u) : TapUp (black F m Q) (F.beam Q u) u
  lateBeam [F.Admit Q] (m d : ℕ) (hd : d ≤ m) (u) :
    TapUp (lateBlack F m Q d hd) (Reel.pause d (F.beam Q u)) u
  path {m n : ℕ} (d : RegisterList F m n Q) (y z) (u v : ℝ) (iy : Ice d y u) (iz : Ice d z v) :
    dist y z ^ 2 = tilt F m n ^ 2 * (2 * (u-v)^2 * width Q)
  join {m n : ℕ} (R : Type) [Finite R] [Nonempty R]
    (d : RegisterList F m n Q) (e : RegisterList F m n R) (y z) (u : ℝ)
    (iy : Ice d y u) (iz : Ice e z u) :
    Ice (d.join e) (y ⊠ z) u
  joinTap {m n : ℕ} (R : Type) [Finite R] [Nonempty R]
    (d : RegisterList F m n Q) (e : RegisterList F m n R) (y z) (u : ℝ)
    (iy : TapUp d y u) (iz : TapUp e z u) :
    TapUp (d.join e) (y ⊠ z) u

section
variable (A Q : Type) [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype Q] [DecidableEq Q] [Nonempty Q]

abbrev choir (n : ℕ) (p : A → Q → ℂ) :=
  drive F n fun v => wave fun q => F.k * p v q

abbrev nextPair (n : ℕ) := weaveG ⨟ F.nextG n A ⨷ F.nextG n Q

abbrev optic [F.Admit A] [F.Admit Q] (n : ℕ) :=
  (black F n A).pair (white F n Q)

/-- Every old-plus-fresh cart: a coherent action at all stages. -/
structure LiftedGateBounds [F.Admit A] [F.Admit Q] (g : A → ComplexGL Q) : Prop where
  usable (n : ℕ) : (optic F A Q n).Usable (drive F n g)
  cog (n : ℕ) :
    let c := optic F A Q
    Reel.advance (c n).birth (c n).birth ((c n).cog (drive F n g)) =
      (c (n+1)).cog (drive F (n+1) g)
  act (n : ℕ) :
    (optic F A Q n).act (drive F n g) = (optic F A Q 0).act (drive F 0 g)

/-- Fixed conditional operations. -/
structure ControlledGateLaws : Prop where
  run (n : ℕ) (g : A → ComplexGL Q) (j) :
    glide (drive F n g j) = F.zipG n A Q ⨟ ride F n (block g) ⨟ invG (F.zipG n A Q)
  next (n : ℕ) (g : A → ComplexGL Q) :
    let r (i) := ride F i (block g)
    F.nextG n _ ⨟ r (n+1) = r n ⨷ r n ⨟ F.nextG n _
  nextPair_drive (n : ℕ) (g : A → ComplexGL Q) (j) :
    let r (i) := glide (drive F i g j)
    nextPair F A Q n ⨟ r (n+1) = r n ⨷ r n ⨟ nextPair F A Q n
  high [F.Admit A] [F.Admit Q] (g : A → ComplexGL Q) : LiftedGateBounds F A Q g
  cost (m n : ℕ) (g : A → ComplexGL Q) :
    Ceiling (drive F n g) m (√(2^n) * sd (pitch (block g)) / F.unit m)
  song (m n : ℕ) (p : A → Q → ℂ) :
    Ceiling (choir F A Q n p) m (√2 * rmsRe p * tilt F m n)
  test (m n : ℕ) (c : RegisterList F m n A) (d : RegisterList F m n Q)
    (x y u) (t : TapUp c x u) (iy : Ice d y u) (g : A → ComplexGL Q) :
    (c.pair d).Deal (x ⊠ y) (drive F n g) (√(2^n) * sd (pitch (block g)) / F.unit m)
  pairs (m n : ℕ) (c : RegisterList F m n A) (d : RegisterList F m n Q)
    (e : RegisterList F m n Bit) (x y h u) (iy : Ice d y u) (ih : Ice e h u)
    (w : Q → ℂ) (s : CuspComparison.EvenList w) (z : A → ℂ) :
    let g := choir F A Q n (CuspComparison.tone z w)
    let k := choir F A (Q × Bit) n (CuspComparison.tone z (duo w))
    (c.pair d).Usable g →
      (c.pair (d.join e)).Usable k ∧
        (c.pair (d.join e)).fee (x ⊠ y ⊠ h) k = (c.pair d).fee (x ⊠ y) g

end

structure Prices : Prop where
  tilt_birth (m d : ℕ) (h : d ≤ m) : tilt F m (m-d) = 1 / √(2^d)
  fourierGateBounds : FourierGateBounds F
  melt (m n : ℕ) (A : Type) [Alphabet A] : ThermalGatePrices F m n A ∧ ReadingScaleBounds F A
  ice (Q : Type) [Finite Q] [Nonempty Q] : QuantumScaleBounds F Q
  controlledGateLaws (A Q : Type) [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype Q] [DecidableEq Q] [Nonempty Q] : ControlledGateLaws F A Q

structure Paths : Prop where
  prices [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] [F.MatchedTemperature] :
    Prices F
  tiny (R : ℝ) {b B : ℝ} (hb : 0 < b) (hB : 1 ≤ B) :
    ∃ r C : ℝ, 0 < r ∧ 1 ≤ C ∧
    ∀ [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] [F.MatchedTemperature]
      (m n : ℕ) (Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q] {l u a : ℝ},
      |l| ≤ R → |u| ≤ R → b ≤ a →
      ∀ {X : Track F} (c : Cart m X) (d : RegisterList F m n Q) (x y), (∀ j, (X j).Warm) →
      TapUp c x l → Ice d y u →
      ∀ w : F.J → F.ι → Q → ℂ, (∀ j i q, ‖w j i q‖ ≤ B) →
      (∀ j i, CuspComparison.EvenList (w j i)) →
      ∀ z : Route n X → ℂ, (∀ t, ‖z t‖ ≤ Real.exp (-a * F.k)) →
      (c.pair d).Deal (x ⊠ y)
        (route fun t => wave fun q => F.k * (z t * w t.1 t.2.1 q))
        (C * Real.exp (-r*a) * tilt F m n)

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
