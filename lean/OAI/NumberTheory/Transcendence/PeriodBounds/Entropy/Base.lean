module

public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Geodesic
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Interpolation
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Shannon

/-!
# Finite classical wire spaces

Abstract interface for wires at one scale, modeled on §D.
Coordinates are labels; no preferred group structure until one is supplied.

* Arena takes types to metric spaces of states. Supported types: prime-power alphabets.
  (The convention of also accepting all others, with empty space of states,
  allows the use of an unbundled type and simple gates, with fewer hypotheses.)
* The anchor line and reading rays are reference states. Reading a
  finer partition costs more (squared speed is Shannon entropy),
  with exact orthogonality on refinements.
* Shift and length are defined everywhere by CAT geometry of the anchor;
  normalization chosen to make length additive.
* Flip-pair operators are used to treat orthogonal projections onto product
  states (the splitting operation) without losing tensor compatibility.

This file gives the interface and shift-length identities.
Concrete realization is separate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

export OAI.Analysis.Harmonic (circleMeasure)

variable [Digit]

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter
open scoped unitInterval Topology NNReal

structure Arena where
  S : Type → Type 1
  [metric : ∀ X, MetricSpace (S X)]
  [complete : ∀ X, CompleteSpace (S X)]
  [space : ∀ X, Space (S X)]
  [wSpace : ∀ X, WSpace (S X)]
  [disk : ∀ X, DiskSpace (S X)]
  [wires : Wires S]
  [rig : IsometricGates S]
  [nice : Nice S]
  [wet : PreservesInterpolation S]
  alphabet {X : Type} (x : S X) : Alphabet X
  anchor (X : Type) [Alphabet X] (t : ℝ) : S X
  dist_anchor_sq (X : Type) [Alphabet X] (s t : ℝ) :
    dist (anchor X s) (anchor X t) ^ 2 = (s - t) ^ 2 * width X
  anchor_prod (X Y : Type) [Alphabet X] [Alphabet Y] (t : ℝ) :
    anchor (X × Y) t = anchor X t ⊠ anchor Y t
  run_anchor {X Y : Type} [Alphabet X] [Alphabet Y] (e : X ≃ Y) (t : ℝ) :
    run e (anchor X t) = anchor Y t
  healthy {X : Type} [Alphabet X] (l : Line (S X)) :
    (∀ t, l t = anchor X t) → ∀ x, x ∈ l.parallel

  /-- Reading (only used for nonnegative time). -/
  read {X Y : Type} [Alphabet X] (f : X → Y) (t : ℝ) : S X
  dist_read_sq {X Y : Type} [Alphabet X] (f : X → Y) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (read f s) (read f t) ^ 2 = (s - t) ^ 2 * shannon f
  read_zero {X Y : Type} [Alphabet X] (f : X → Y) : read f 0 = anchor X 0
  read_id (X : Type) [Alphabet X] {t : ℝ} (ht : 0 ≤ t) : read (@id X) t = anchor X t
  read_pair {X Y Z W : Type} [Alphabet X] [Alphabet Z] (f : X → Y) (g : Z → W)
    {t : ℝ} (ht : 0 ≤ t) :
    read (Prod.map f g) t = read f t ⊠ read g t
  run_read {X Y Z : Type} [Alphabet X] [Alphabet Y] (e : X ≃ Y) (f : X → Z)
    {t : ℝ} (ht : 0 ≤ t) :
    run e (read f t) = read (f ∘ e.symm) t
  dist_read_of_refines {X Y Z : Type} [Alphabet X] {f : X → Y} {g : X → Z}
    (h : Refines f g) {t : ℝ} (ht : 0 ≤ t) :
    dist (read f t) (read g t) ^ 2 = t ^ 2 * (shannon f - shannon g)

  /-- Flip (in the intended model, a pair shuffle on the first register).
  Approaching invariance under these isometries detects products. -/
  flipPair {X Y : Type} (n : ℕ) (x : S (X × Y)) : S (X × Y)
  isometry_flipPair {X Y : Type} (n : ℕ) : Isometry (flipPair (X := X) (Y := Y) n)
  wMap_flipPair {X Y : Type} (n : ℕ) : WMap (flipPair (X := X) (Y := Y) n)
  flipPair_pack {X Y Z W : Type} (n : ℕ) (x : S (X × Y)) (z : S (Z × W)) :
    flipPair n (run (Equiv.prodProdProdComm ..) (x ⊠ z)) =
      run (Equiv.prodProdProdComm ..) (flipPair n x ⊠ flipPair n z)
  tendsto_flipPair_iff {X Y : Type} (x : S (X × Y)) :
    Tendsto (fun n => flipPair n x) atTop (𝓝 x) ↔ ∃ a : S X, ∃ b : S Y, x = a ⊠ b

instance : CoeFun Arena (fun _ => Type → Type 1) := ⟨Arena.S⟩

namespace Arena

attribute [instance] Arena.metric Arena.complete Arena.space Arena.wSpace Arena.disk Arena.wires
  Arena.rig Arena.nice Arena.wet

variable (A : Arena) {X Y : Type}

instance [Alphabet X] : Nonempty (A X) := ⟨A.anchor X 0⟩

instance [Subsingleton X] : Subsingleton (A X) := by
  constructor
  intro x y
  have g : (swapG : X ◇ X ⇝ X ◇ X) = idG :=
    Equiv.ext fun _ => Subsingleton.elim _ _
  have h := sq_pack x y y x
  have s := run_swap x y
  rw [g, run_id] at s
  rw [s, dist_self, dist_comm y x] at h
  apply dist_eq_zero.mp
  nlinarith

theorem unit_subsingleton : Subsingleton (A Unit) := inferInstance

def anchorLine (X : Type) [Alphabet X] : Line (A X) where
  path := A.anchor X
  speed := √(width X)
  dist_eq s t := by
    refine (sq_eq_sq₀ dist_nonneg (mul_nonneg dist_nonneg (Real.sqrt_nonneg _))).mp ?_
    rw [A.dist_anchor_sq, mul_pow, Real.dist_eq, sq_abs, Real.sq_sqrt (width_nonneg _)]

@[simp] theorem anchorLine_apply (X : Type) [Alphabet X] (t : ℝ) :
    A.anchorLine X t = A.anchor X t := rfl

@[simp] theorem anchorLine_speed (X : Type) [Alphabet X] :
    (A.anchorLine X).speed = √(width X) := rfl

theorem anchorLine_prod (X Y : Type) [Alphabet X] [Alphabet Y] :
    A.anchorLine (X × Y) = (A.anchorLine X).pack (A.anchorLine Y) :=
  Line.ext (A.anchor_prod X Y)

theorem anchorLine_map [Alphabet X] [Alphabet Y] (e : X ≃ Y) :
    (A.anchorLine X).map (isometry_run e) = A.anchorLine Y :=
  Line.ext (A.run_anchor e)

@[fun_prop] theorem continuous_anchor (X : Type) [Alphabet X] :
    Continuous (A.anchor X) := (A.anchorLine X).continuous

theorem dist_anchor (X : Type) [Alphabet X] (s t : ℝ) :
    dist (A.anchor X s) (A.anchor X t) = dist s t * √(width X) :=
  (A.anchorLine X).dist_eq s t

theorem parallel [Alphabet X] (x : A X) : x ∈ (A.anchorLine X).parallel :=
  A.healthy _ (fun _ => rfl) x

/-! ## Shift and length -/

def length (x : A X) : ℝ :=
  letI := A.alphabet x;
  -(A.anchorLine X).pos.bus x

def shift (x : A X) (t : ℝ) : A X :=
  letI := A.alphabet x
  (A.anchorLine X).shift t x

theorem length_def [Alphabet X] (x : A X) :
    A.length x = -(A.anchorLine X).pos.bus x := rfl

theorem length_neg [Alphabet X] (x : A X) :
    A.length x = (A.anchorLine X).neg.bus x := by
  rw [length_def]
  have h : (A.anchorLine X).pos.bus x + (A.anchorLine X).neg.bus x = 0 := A.parallel x
  linarith

@[simp] theorem length_anchor (X : Type) [Alphabet X] (t : ℝ) :
    A.length (A.anchor X t) = t * width X := by
  rw [length_neg, ← anchorLine_apply, Line.neg_bus, anchorLine_speed, Real.sq_sqrt (width_nonneg _)]

theorem lipschitz_length (X : Type) :
    LipschitzWith ⟨√(width X), Real.sqrt_nonneg _⟩ (A.length (X := X)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  let := A.alphabet x
  rw [length_neg, length_neg]
  exact (A.anchorLine X).neg.lipschitz_bus.dist_le_mul x y

@[fun_prop] theorem continuous_length : Continuous (A.length (X := X)) :=
  (A.lipschitz_length X).continuous

@[simp] theorem length_pack (x : A X) (y : A Y) :
    A.length (x ⊠ y) = A.length x + A.length y := by
  let := A.alphabet x
  let := A.alphabet y
  rw [length_neg, length_neg, length_neg, anchorLine_prod, Line.pack_neg, Ray.bus_pack]

@[simp] theorem length_run (e : X ≃ Y) (x : A X) : A.length (run e x) = A.length x := by
  let := A.alphabet x
  let := A.alphabet (run e x)
  rw [length_neg, length_neg, ← A.anchorLine_map e]
  exact Ray.bus_map (A.anchorLine X).neg (isometry_run e) x

@[simp] theorem length_chord (x y : A X) (t : I) :
    A.length (chord x y t) = (1 - (t : ℝ)) * A.length x + t * A.length y := by
  let := A.alphabet x
  apply le_antisymm
  · rw [length_neg, length_neg, length_neg]
    exact (A.anchorLine X).neg.bus_chord x y t
  · rw [length_def, length_def, length_def]
    linear_combination (A.anchorLine X).pos.bus_chord x y t

theorem shift_def [Alphabet X] (x : A X) (t : ℝ) :
    A.shift x t = (A.anchorLine X).shift t x := rfl

@[simp] theorem shift_zero (x : A X) : A.shift x 0 = x :=
  letI := A.alphabet x
  (A.anchorLine X).shift_zero x

@[simp] theorem shift_shift (x : A X) (s t : ℝ) : A.shift (A.shift x s) t = A.shift x (s + t) :=
  letI := A.alphabet x
  ((A.anchorLine X).shift_add (A.parallel x) s t).symm

@[simp] theorem shift_anchor (X : Type) [Alphabet X] (s t : ℝ) :
    A.shift (A.anchor X s) t = A.anchor X (s + t) :=
  (A.anchorLine X).shift_line s t

@[simp] theorem length_shift (x : A X) (t : ℝ) :
    A.length (A.shift x t) = A.length x + t * width X := by
  let := A.alphabet x
  rw [length_def, length_def, shift_def, Line.bus_shift _ (A.parallel x), anchorLine_speed,
    Real.sq_sqrt (width_nonneg _)]
  ring

@[simp] theorem dist_shift_shift (x y : A X) (t : ℝ) :
    dist (A.shift x t) (A.shift y t) = dist x y :=
  letI := A.alphabet x
  (A.anchorLine X).dist_shift_shift (A.parallel x) (A.parallel y) t

theorem dist_shift_sq (x y : A X) (s : ℝ) :
    dist (A.shift x s) y ^ 2 =
      dist x y ^ 2 + 2 * s * (A.length x - A.length y) + s ^ 2 * width X := by
  let := A.alphabet x
  rw [length_def, length_def, shift_def, Line.dist_shift_sq _ (A.parallel x) (A.parallel y),
    mul_pow, anchorLine_speed, Real.sq_sqrt (width_nonneg _), neg_sub_neg]

theorem dist_shift_time (x : A X) (s t : ℝ) :
    dist (A.shift x s) (A.shift x t) = dist s t * √(width X) :=
  letI := A.alphabet x
  (A.anchorLine X).dist_shift_time (A.parallel x) s t

theorem isometry_shift (t : ℝ) : Isometry (fun x : A X => A.shift x t) :=
  Isometry.of_dist_eq fun x y => A.dist_shift_shift x y t

@[fun_prop] theorem continuous_shift :
    Continuous (fun p : A X × ℝ => A.shift p.1 p.2) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  let := A.alphabet p.1
  exact ((A.anchorLine X).continuous_shift.comp continuous_swap).continuousAt

theorem shift_pack (x : A X) (y : A Y) (t : ℝ) :
    A.shift (x ⊠ y) t = A.shift x t ⊠ A.shift y t := by
  let := A.alphabet x
  let := A.alphabet y
  rw [shift_def, shift_def, shift_def, anchorLine_prod, Line.shift_pack]

theorem run_shift (e : X ≃ Y) (x : A X) (t : ℝ) :
    run e (A.shift x t) = A.shift (run e x) t := by
  let := A.alphabet x
  let := A.alphabet (run e x)
  rw [shift_def, shift_def, ← A.anchorLine_map e, Line.shift_map]

/-! ## Reading rays -/

section
variable [Alphabet X]

def readRay (f : X → Y) : Ray (A X) where
  path t := A.read f t
  speed := √(shannon f)
  dist_eq s t := by
    refine (sq_eq_sq₀ dist_nonneg (mul_nonneg dist_nonneg (Real.sqrt_nonneg _))).mp ?_
    rw [A.dist_read_sq f (s := (s : ℝ)) (t := (t : ℝ)) s.2 t.2, mul_pow, NNReal.dist_eq, sq_abs,
      Real.sq_sqrt (shannon_nonneg f)]

@[simp] theorem readRay_speed (f : X → Y) : (A.readRay f).speed = √(shannon f) := rfl

@[simp] theorem readRay_apply (f : X → Y) (t : ℝ≥0) : A.readRay f t = A.read f t := rfl

attribute [simp] read_zero

theorem readRay_id : A.readRay (@id X) = (A.anchorLine X).pos :=
  Ray.ext fun t => A.read_id X t.2

theorem length_read (f : X → Y) {t : ℝ} (ht : 0 ≤ t) :
    A.length (A.read f t) = t * shannon f := by
  rcases ht.eq_or_lt with he | hp
  · rw [← he, read_zero, length_anchor, zero_mul, zero_mul]
  have h := A.dist_read_of_refines (Refines.id (g := f)) ht
  rw [A.read_id X ht, shannon_id] at h
  have h₀ := A.dist_read_sq f le_rfl ht
  rw [A.read_zero] at h₀
  have hs := A.dist_shift_sq (A.anchor X 0) (A.read f t) t
  rw [shift_anchor, zero_add, length_anchor, h, h₀] at hs
  apply mul_left_cancel₀ hp.ne'
  linear_combination hs / 2

end

end Arena
end OAI.NumberTheory.Transcendence.PeriodBounds
