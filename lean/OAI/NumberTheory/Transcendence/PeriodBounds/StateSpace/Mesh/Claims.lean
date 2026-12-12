module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.BitTests
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Implementation
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RegionOp

/-!
# Statements for *Arithmetic estimates* §§E1–3

* `RareClaim`: Lemma E.3 (also *p-adic Schanuel* L11137ff).
* `CubeClaim`: Implementation laws, §E3b L9968–9994 (also *p-adic Schanuel* L11186ff).
* `ExampleClaim`: caps really needed; binary step fails (*p-adic Schanuel* two-digit
  carry observation too).
* `BakerFacts`: baker grid step (also *p-adic Schanuel* L11187–90).

For claims about Arena the interpretation on the concrete Arena
uses the §D backing (in particular, availability of `Arena.FlagInterpolation`
and `Arena.Fold`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open scoped Topology

/-! ## Rare motion -/

open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open Arena

/-- Small-support motion estimates at the letters. The constant
is uniform even in the radix if the alphabet size is measured via
its log. Squared-distance exponent 1/2 (= distance exponent 1/4).

`common` generalizes the matching case to permutations whose changes
are in {0, d, -d}. `controlled` uses the spectator bound. It includes
the unassisted case; we state that too (`bare`).

`bits`: even if there are additional digits held unchanged (usual additive
digit convention: subtracting the contribution of the selected digits gives
the rest).

`fresh`: also the fresh hot digit test with common transposition (or
permutation), in the setting of *p-adic Schanuel* L11138–44. Either digit reading
together with the event bit determines the other by definition; we state
the quantitative consequences.
-/
structure RareEstimates (C : ℝ) [Digit] (A : Arena) (t : Therm) : Prop where
  common {X : Type} [Alphabet X] [AddCommGroup X]
      (x : A X) (hx : Caps t.l t.u x) (p : Equiv.Perm X)
      (d : X) (h : ∀ i, p i = i ∨ p i = i+d ∨ p i = i-d)
      (ε : ℝ) (hε : (unif X).prob (fun i => p i ≠ i) ≤ ε) :
    dist x (run p x) ^ 2 ≤ C * t.width ^ 2 * √ε
  bare {X : Type} [Alphabet X] [AddCommGroup X]
      (x : A X) (hx : Caps t.l t.u x) (p : Equiv.Perm X)
      (ε : ℝ) (hε : (unif X).prob (fun i => p i ≠ i) ≤ ε) :
    dist x (run p x) ^ 2 ≤ C * t.width ^ 2 * √ε * (1 + width X)
  controlled {X Y : Type} [Alphabet X] [Alphabet Y] [AddCommGroup X]
      (x : A X) (hx : Caps t.l t.u x) (p : Y → Equiv.Perm X)
      (ε : ℝ) (hε : ∀ y, (unif X).prob (fun i => p y i ≠ i) ≤ ε) :
    let z := A.anchor Y t.u ⊠ x
    dist z (run (byKey p) z) ^ 2 ≤ C * t.width ^ 2 * √ε * (1 + width X)
  bits {X Z : Type} [Alphabet X] [AddCommGroup X] [Alphabet Z]
      (x : A X) (hx : Caps t.l t.u x) (p : Equiv.Perm X)
      (bits : X → Z) (part : Z → X)
      (hp : ∀ i, p i - part (bits (p i)) = i - part (bits i))
      (ε : ℝ) (hε : (unif X).prob (fun i => p i ≠ i) ≤ ε) :
    dist x (run p x) ^ 2 ≤ C * t.width ^ 2 * √ε * (1 + width Z)
  bits_controlled {X Y Z : Type} [Alphabet X] [Alphabet Y] [Alphabet Z] [AddCommGroup X]
      (x : A X) (hx : Caps t.l t.u x) (p : Y → Equiv.Perm X)
      (bits : X → Z) (part : Z → X)
      (hp : ∀ y i, p y i - part (bits (p y i)) = i - part (bits i))
      (ε : ℝ) (hε : ∀ y, (unif X).prob (fun i => p y i ≠ i) ≤ ε) :
    let z := A.anchor Y t.u ⊠ x
    dist z (run (byKey p) z) ^ 2 ≤ C * t.width ^ 2 * √ε * (1 + width Z)
  fresh {X Y : Type} [Alphabet X] [Alphabet Y]
      (x : A X) (hx : Lower t.l x) (E : X × Y → Bool)
      (σ : Equiv.Perm Y) (p : Equiv.Perm (X × Y))
      (h : ∀ a, p a = (a.1, if E a then σ a.2 else a.2)) :
    let ε := (unif (X × Y)).prob (fun a => E a = true)
    let old : X × Y → Y := Prod.snd
    let new : X × Y → Y := Prod.snd ∘ p
    let joint := shannon (fun a => (old a, new a))
    let cold := x ⊠ A.anchor Y t.l
    let hot := x ⊠ A.anchor Y t.u
    joint - shannon old ≤ Real.binEntropy ε ∧
      joint - shannon new ≤ Real.binEntropy ε ∧
      run p cold = cold ∧
      dist hot (run p hot) ^ 2 ≤ C * t.width ^ 2 * √ε

/-- Conversion of rare-motion bounds with caps of bounded width, in raw
distance, matching constant/exponent and powers as in *Arithmetic estimates* Lemma E.3.
`b` is the number of bits there, number of digits here. -/
def RareConversion (C : ℝ) [Digit] : Prop :=
  ∀ M : ℝ, ∃ K : ℝ, 0 < K ∧
    ∀ t : Therm, t.width ≤ M → ∀ ε : ℝ, 0 ≤ ε → ∀ d : ℝ,
     (d ^ 2 ≤ C * t.width ^ 2 * √ε → d ≤ K * ε ^ (1/4:ℝ)) ∧
     (∀ (X : Type) (b : ℕ), Nat.card X = Digit.val ^ b →
       d ^ 2 ≤ C * t.width ^ 2 * √ε * (1 + width X) →
       d ≤ K * ((b:ℝ)+1) ^ K * ε ^ (1/4:ℝ))

/-- *Arithmetic estimates* Lemma E.3 and *p-adic Schanuel* small support extension. -/
def RareClaim : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ [Digit], RareConversion C ∧
    ∀ (A : Arena) [A.FlagInterpolation] (t : Therm), RareEstimates C A t

/-!
## Cube implementation laws
-/

namespace Cube
open MeasureTheory
variable {ι : Type} [Fintype ι]

/-- Cube reduction. -/
def reduced (g : Matrix ι ι ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun i => Int.fract (g.mulVec x i)

/-- The cube bookkeeping conventions.

The map need only be defined meaningfully on `off s`. This spec records
that our `Model` predicate for such maps—injective into the half-open cube
there, affine on pieces with linear part g—captures all the model data in
*Arithmetic estimates* §E3b. In particular it records measure preservation (on that domain)
and actual bijectivity away from boundaries. With `Tracks` the ignored
sites near boundaries have the requisite uniform bounds.
-/
structure ModelResults (ι : Type) [Fintype ι] [DecidableEq ι] : Prop where
  open_off (s : Finset (Wall ι)) : IsOpen (off s)
  full_off (s : Finset (Wall ι)) :
    volume ({x | ∀ i, x i ∈ Set.Ico (0:ℝ) 1} \ off s) = 0
  piece_criterion {s : Finset (Wall ι)} {g : Matrix ι ι ℝ} {f : (ι → ℝ) → ι → ℝ}
      (maps : ∀ x ∈ off s, ∀ i, f x i ∈ Set.Ico (0:ℝ) 1)
      (inj : Set.InjOn f (off s)) :
    Model s g f ↔ ∀ x ∈ off s, HasFDerivAt f (Matrix.toLin' g).toContinuousLinearMap x

  image {s : Finset (Wall ι)} {g : Matrix ι ι ℝ} {f : (ι → ℝ) → ι → ℝ} (hg : |g.det| = 1)
      (hf : Model s g f) :
    IsOpen (f '' off s) ∧ f '' off s ⊆ room ι ∧ ∃ t, off t ⊆ f '' off s
  volume_preserving {s : Finset (Wall ι)} {g : Matrix ι ι ℝ} {f : (ι → ℝ) → ι → ℝ}
      (hg : |g.det| = 1) (hf : Model s g f) {r : Set (ι → ℝ)} (hr : MeasurableSet r) :
    MeasurableSet (off s ∩ f ⁻¹' r) ∧ volume (off s ∩ f ⁻¹' r) = volume (room ι ∩ r)

def equidistant (q : ℕ) : Set ℝ :=
  {x | ∃ k : ℕ, k < q ∧ x = k / (q : ℝ)}

variable [Digit]

/-- Grid bookkeeping for `box.site` and `Implements`. -/
structure GridResults (ι : Type) [Fintype ι] [DecidableEq ι] : Prop where
  sites (n : ℕ) :
    Set.BijOn (box.site : box ι n → _) Set.univ
      {x | ∀ i, x i ∈ equidistant (Digit.val ^ (2*n))}
  edges : ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset (Wall ι)) (n : ℕ) (r : ℝ), 0 ≤ r →
    (Nat.card {x : box ι n // ∃ y ∉ off s, dist x.site y ≤ r} : ℝ)
      ≤ C * (1 + s.card) * (mesh n + r) * Nat.card (box ι n)
  mono {K L : ℝ} {s : Finset (Wall ι)} {g : Matrix ι ι ℝ}
      {f : (ι → ℝ) → ι → ℝ} {n} {p : Equiv.Perm (box ι n)} :
    Tracks K s g f p → K ≤ L → Tracks L s g f p
  repair (K : ℝ) :
    ∃ L, ∀ {s : Finset (Wall ι)} {g : Matrix ι ι ℝ} {f : (ι → ℝ) → ι → ℝ} {n}
      {p : Equiv.Perm (box ι n)}, |g.det| = 1 → Tracks K s g f p →
      Implements L g p ∧
        (Nat.card {x : box ι n // x.site ∉ off s ∨ L * mesh n < dist (p x).site (f x.site)} : ℝ)
        ≤ loss L n * Nat.card (box ι n)
  tracks (K : ℝ) (a : Bond) :
    ∃ L, ∀ {s : Finset (Wall ι)} {g : Matrix ι ι ℝ} {f : (ι → ℝ) → ι → ℝ} {n}
      {p : Equiv.Perm (box ι n)}, Model s g f → (s.card : ℝ) ≤ K →
      ((Nat.card {x : box ι n // x.site ∈ off s ∧ K * mesh n < dist (p x).site (f x.site)} : ℝ)
        ≤ a.fee n * Nat.card (box ι n)) →
      Tracks L s g f p

structure ImplementationResults (ι : Type) [Fintype ι] [DecidableEq ι] : Prop where
  compose (K : ℝ) :
    ∃ L, ∀ {s t : Finset (Wall ι)} {g h : Matrix ι ι ℝ} {f e : (ι → ℝ) → ι → ℝ},
      |g.det| = 1 → |h.det| = 1 → Model s g f → Model t h e →
      |(h*g).det| = 1 ∧
      ∃ u, off u ⊆ off s ∩ f ⁻¹' (off t) ∧ Model u (h * g) (e ∘ f) ∧
       ∀ {n} {p q : Equiv.Perm (box ι n)}, Tracks K s g f p → Tracks K t h e q →
        Tracks L u (h * g) (e ∘ f) (p.trans q)
  invert (K : ℝ) :
    ∃ L, ∀ {s : Finset (Wall ι)} {g : Matrix ι ι ℝ} {f : (ι → ℝ) → ι → ℝ},
      |g.det| = 1 → Model s g f →
      |(g⁻¹).det| = 1 ∧ g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 ∧
      ∃ t e, Model t g⁻¹ e ∧ Set.MapsTo e (off t) (off s) ∧
       Set.LeftInvOn e f (off s) ∧ Set.RightInvOn e f (off t) ∧
       ∀ {n} {p : Equiv.Perm (box ι n)}, Tracks K s g f p → Tracks L t g⁻¹ e p.symm
  integral {g : Matrix ι ι ℤ} (hg : IsUnit g.det) :
    let G := g.map (Int.castRingHom ℝ)
    |G.det| = 1 ∧ ∃ K s, ∀ n : ℕ,
      let p : Equiv.Perm (box ι n) := ((Region.radius n).aut hg).toEquiv
      Tracks K s G (reduced G) p ∧ ∀ x, (p x).site = reduced G x.site
  transvection (M : ℝ) :
    ∃ K, ∀ (i j : ι), i ≠ j → ∀ (c : ℝ), |c| ≤ M →
     let g := Matrix.transvection i j c
     |g.det| = 1 ∧ ∃ s, ∀ n : ℕ, ∃ p : Equiv.Perm (box ι n), Tracks K s g (reduced g) p ∧
       ∀ x, p x = x + Pi.single i (round (c * (ZMod.val (x j) : ℝ)))
  compact {S : Set (Matrix ι ι ℝ)} (hS : IsCompact S) :
    ∃ K, ∀ g ∈ S, |g.det| = 1 →
      ∃ s f, ∀ n : ℕ, ∃ p : Equiv.Perm (box ι n), Tracks K s g f p

end Cube

/-- Local elementary decomposition. Fixed reflection when needed,
followed by a fixed list of elementary matrices with coefficients
depending continuously on the matrix.
-/
def ElementaryResult (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ g : Matrix ι ι ℝ, |g.det| = 1 →
    ∃ (d : Matrix ι ι ℝ) (l : List (ι × ι × (Matrix ι ι ℝ → ℝ))) (U : Set (Matrix ι ι ℝ)),
       (if g.det = 1 then d = 1 else
         ∃ i : ι, d = 1 - Matrix.single i i 2) ∧
       U ∈ 𝓝 g ∧
       (∀ a ∈ l, a.1 ≠ a.2.1 ∧ ContinuousOn a.2.2 U) ∧
       ∀ h ∈ U, |h.det| = 1 →
         d * (l.map fun a => Matrix.transvection a.1 a.2.1 (a.2.2 h)).prod = h

/-- Cube implementation laws. -/
def CubeClaim : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
    Cube.ModelResults ι ∧ ElementaryResult ι ∧
      ∀ [Digit], Cube.GridResults ι ∧ Cube.ImplementationResults ι

/-! ## Cap examples -/

namespace Example
open Arena
variable [Digit]

def atom (j : ℤ) : DigitBand Unit :=
  (Region.mk j (j+1) (by omega)).all Unit

def spike (A : Arena) (t : Therm) (j : ℤ) (v : ℝ) : AmbientSpace A t Unit :=
  AmbientSpace.embed t (A.anchor (Labels (atom j)) v)

structure Variation (A : Arena) (t : Therm) (j : ℤ) : Prop where
  base : spike A t j t.u = AmbientSpace.step A t Unit j
  mem (v : ℝ) : spike A t j v ∈ AmbientSpace.ambient A t Unit
  split (v : ℝ) (B : DigitBand Unit) (s : Tail) (i : ℕ) (hi : 1 ≤ i) :
    B.Split t s (s.cut j i) ((spike A t j v).restrict B) 0
  ell (v : ℝ) :
    (spike A t j v).length - (spike A t j t.u).length =
      (v - t.u) * Real.log Digit.val
  band (v : ℝ) {B : DigitBand Unit} (h : atom j ≤ B) (h₀ : radial 0 ≤ B) :
    B.len t ((spike A t j v).restrict B) = (spike A t j v).length
  arbitrary (r : ℝ) : ∃ v, (spike A t j v).length = r
  distance (v : ℝ) :
    dist (spike A t j v) (spike A t j t.u) =
      |v - t.u| * √(Real.log Digit.val)

abbrev Digits (ι : Type) := ι → ZMod Digit.val
def low {ι : Type} (x : box ι 1) : Digits ι := fun i => (x i).val
def high {ι : Type} (x : box ι 1) : Digits ι := fun i => (((x i).val / Digit.val : ℕ) : ZMod Digit.val)

structure BandDemo (A : Arena) (t : Therm) (ι : Type) [Finite ι] [Nonempty ι] : Prop where
  band : (AmbientSpace.step A t ι 0).rho 1 = (radial 1).step A t 0
  reads : ((radial 1).step A t 0 : A (box ι 1)) = A.shift (A.read high t.width) t.l
  pair : Function.Bijective (fun x : box ι 1 => (low x, high x))
  change (x : box ι 1) (i : ι) :
    high (x+1) i = high x i + if low x i = -1 then 1 else 0
  distribution :
    let μ := unif (box ι 1)
    let lowunit : box ι 1 → Digits ι := fun x => high (x+1)
    μ.map high = unif _ ∧ μ.map lowunit = unif _ ∧
     (μ.map (fun x => (high x, lowunit x)) = (μ.map high).prod (μ.map lowunit) ↔
       Digit.val = 2)
  reads_new :
    let x : A (box ι 1) := (radial 1).step A t 0
    run (Equiv.addRight 1).symm x =
      A.shift (A.read (fun y => high (y+1)) t.width) t.l
  binary (h : Digit.val = 2) :
    let x : A (box ι 1) := (radial 1).step A t 0
    dist x (run (Equiv.addRight 1).symm x) ^ 2 =
      Nat.card ι * (2 * t.width ^ 2 * Real.log 2)
  not_constant :
    let x : A (box ι 1) := (radial 1).step A t 0
    run (Equiv.addRight 1).symm x ≠ x
  not_upper (u : ℝ) : ¬ Upper u ((radial 1).step A t 0 : A (box ι 1))
  not_member : AmbientSpace.step A t ι 0 ∉ StateSpace.carrier A t ι

end Example

/-- Tail examples, *Arithmetic estimates* L9816–35 and *p-adic Schanuel* L11182–85. -/
def ExampleClaim : Prop :=
  ∀ [Digit] (A : Arena) [A.FlagInterpolation] [A.Fold] (t : Therm), 0 < t.width →
    (∀ j, Example.Variation A t j) ∧
      ∀ (ι : Type) [Finite ι] [Nonempty ι], Example.BandDemo A t ι

/-!
## Baker transformation

Simultaneously raising a wire by one digit and lowering another by one.
We state this one with the exact formula on the grid (rearranging digits)
and its consequence, exactness of the action on states supported away
from the digit ends.
-/

namespace Cube
variable [Digit]

/-- Cube model for the baker transformation (i goes up, j down). -/
def clippedMesh {ι : Type} [DecidableEq ι] (i j : ι) (x : ι → ℝ) : ι → ℝ :=
  fun k =>
    let z := Digit.val * x i
    if k = i then Int.fract z else if k = j then (x j + ⌊z⌋) / Digit.val else x k

structure BakerGrid {ι : Type} [Fintype ι] [DecidableEq ι] (i j : ι) (c : ι → ℤ) {n : ℕ}
    (p : Equiv.Perm (box ι n)) : Prop where
  digits (hn : 0 < n) (x : box ι n) :
    let b := Digit.val
    let r := b^(2*n-1)
    let up := ZMod.val (x i)
    let dn := ZMod.val (x j)
    ZMod.val (p x i) = up % r * b + dn % b ∧
      ZMod.val (p x j) = dn / b + up / r * r ∧
      ∀ k, k ≠ i → k ≠ j → p x k = x k
  shadows_all (x : box ι n) : dist (p x).site (clippedMesh i j x.site) ≤ Digit.val * mesh n
  stage {A : Arena} [A.FlagInterpolation] [A.Fold] (t : Therm) {B : DigitBand ι}
      (h : B ≤ radial n) (h' : B.shift c ≤ radial n) (x : A (Labels B)) :
    run p (DigitBand.grow t h x) =
      DigitBand.grow t h' (run (B.slide c).toEquiv x)

end Cube

/-- Baker law (*Arithmetic estimates* L10175–82 grid claims; *p-adic Schanuel* L11187–90). -/
class BakerLaw [Digit] : Prop where
  baker {ι : Type} [Fintype ι] [DecidableEq ι] (c : ι → ℤ) (i j : ι)
      (hi : c i = 1) (hj : c j = -1) (hk : ∀ k, k ≠ i → k ≠ j → c k = 0) :
    let g := Matrix.diagonal (fun i => tick (c i))
    |g.det| = 1 ∧ ∃ K s, ∀ n : ℕ, ∃ p : Equiv.Perm (box ι n),
      Implements K g p ∧
      Cube.Tracks K s g (Cube.clippedMesh i j) p ∧
      Cube.BakerGrid i j c p

class BakerFacts : Prop where
  law [Digit] : BakerLaw

attribute [instance] BakerFacts.law

end OAI.NumberTheory.Transcendence.PeriodBounds
