module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.RectangleMeasurements
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Center

/-!
# Framing the rectangle

*Arithmetic estimates* H3d, claims for quantitative rectangle comparison.
`Straight` for external ray; `axScreen` gives the framing for one copy
(main state variable, auxiliary register in an arbitrary fixed state).
Syntax for also enlarging the main register by tensor.
`Near` approximately on square. `View` includes quantitative single
rectangle and flow geometry. `Focus` for two-copy estimate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Rect

open Real
open scoped NNReal
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Equiv

universe u

section

variable {ι : Type} {m : ValuedScale ι}
  {X : Safe m → Type u} [Wires X] [∀ A, MetricSpace (X A)]
  {M E S : Safe m}

/-- External ray with possible speed zero.
Only values at nonnegative arguments matter. -/
structure Straight (x : ℝ → X E) : Prop where
  dist_eq {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    dist (x t) (x t') = |t - t'| * dist (x 0) (x 1)
  balanced {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') : Balanced (x t) (x t')

variable [IsometricGates X] [∀ A, Space (X A)]

lemma operand_sq (z y : X M) {a b : X E} (h : Balanced a b) (s : X S) :
    dist (operand z a s) (operand y b s) ^ 2 = dist z y ^ 2 + dist a b ^ 2 := by
  rw [operand, operand, dist_pack_right]
  exact h.sq_pack_right z y

/-- Main×external×auxiliary. -/
def axScreen (M : Safe m) {x : ℝ → X E} (h : Straight x) (s : X S) :
    Screen (X M) (X (ax M E S)) where
  pt y t := operand y (x t) s
  speed := dist (x 0) (x 1)
  nonneg := dist_nonneg
  sq z y t u := by
    refine (operand_sq z y (h.balanced t.coe_nonneg u.coe_nonneg) s).trans ?_
    rw [h.dist_eq t.coe_nonneg u.coe_nonneg, mul_pow, sq_abs]

/-- Axis square tolerance. -/
def square (bm y : X M) (be x : X E) (s : X S) (w : X (ax M E S)) (ε : ℝ) : Prop :=
  Near (dist be x)
    (dist (operand bm be s) w)
    (dist (operand y x s) w)
    (dist (operand bm x s) w) ε

lemma ax_near {x : ℝ → X E} (hx : Straight x) (bm y : X M)
    (s : X S) (w : X (ax M E S)) (ε : ℝ) :
    (axScreen M hx s).near bm y w ε ↔ square bm y (x 0) (x 1) s w ε :=
  Iff.rfl

/-- Prepend a spectator register to main, with reassociation. -/
def prepend {D : Safe m} (d : X D) (w : X (ax M E S)) : X (ax (D ◇ M) E S) :=
  run (invG assocG ⨟ (invG assocG ⨷ idG)) (d ⊠ w)

end

/-- Generic quantitative view statement. -/
def ViewLaw : Prop :=
  ∀ {A B : Type u} [MetricSpace A] [MetricSpace B]
    [Space A] [Space B] [CompleteSpace B] (R : Screen A B)
    {z y : A} {w : B} {ε : ℝ}, R.near z y w ε →
      View R z y w (blur R.speed ε / 3)

/-- Coordinate version and two copies.
`one` just specializes the preceding to `axScreen`.
`two` takes a total isometry setting the
second state on copy two (permutes copies; allows arbitrary main
translation). More precisely, `back` there is the *inverse*
reordering/relabeling, taking frame points x,y,z to
g⁻¹x,z,y, and we pre-compose the comparison by this isometry.
`outputs` records the formula for actual experiment states
in just this form; `pair` the end result.
-/
structure FrameLaw {ι : Type} {m : ValuedScale ι}
    (X : Safe m → Type u) [Wires X] [∀ A, MetricSpace (X A)]
    [IsometricGates X] [∀ A, Space (X A)] [∀ A, CompleteSpace (X A)]
    (M E S : Safe m) : Prop where
  move {N : Safe m} (f : X M → X N) (e : X (ax M E S) → X (ax N E S))
    (ie : Isometry e)
    {bm y : X M} {be x : X E} {s : X S}
    (he : ∀ z a, e (operand z a s) = operand (f z) a s)
    {w ε} (h : square bm y be x s w ε) :
    square (f bm) (f y) be x s (e w) ε
  spectator {D : Safe m} (d : X D) :
    Isometry (fun w : X (ax M E S) => prepend d w) ∧
    ∀ (z : X M) (a : X E) (s : X S), prepend d (operand z a s) = operand (d ⊠ z) a s
  one {x : ℝ → X E} (hx : Straight x)
    {bm y : X M} {s : X S} {w ε}
    (h : square bm y (x 0) (x 1) s w ε) :
    View (axScreen M hx s) bm y w (blur (dist (x 0) (x 1)) ε / 3)
  two {x : ℝ → X E} (hx : Straight x)
    {bm y bm' y' : X M} {s : X S} {w w' ε}
    (h : square bm y (x 0) (x 1) s w ε)
    (h' : square bm' y' (x 0) (x 1) s w' ε)
    (back : X (page M E S) → X (page M E S)) (f : X M → X M)
    (iso : Isometry back)
    (haf : ∀ z a b, back (operand z a s ⊠ b ⊠ s) =
      operand (f z) b s ⊠ a ⊠ s)
    {H J : ℝ} (hH : 2 ≤ H) (hJ : 2 ≤ J) :
    let a := dist (x 0) (x 1)
    Focus H J a (dist (f y) y') (blur a ε)
      (dist (back (w ⊠ x J ⊠ s)) (w' ⊠ x H ⊠ s))
  /-- Explicit description of the two states. On side true, apply
  `post`: swap back, translate by g. -/
  outputs (u : ax M E S ⇝ ax M E S) (g : ∀ i, Perm (M i))
    (bm : X M) (x xh xj : X E) (s : X S) :
    output u g bm x xh xj s false =
      run u (operand bm x s) ⊠ xj ⊠ s ∧
    output u g bm x xh xj s true =
      run (AdmissibleGate.perm (fun i => post (g i) true)) (run u (operand bm x s) ⊠ xh ⊠ s)
  post_operand (g : ∀ i, Perm (M i))
    (y : X M) (a b : X E) (r s : X S) :
    run (AdmissibleGate.perm (X := page M E S) (Y := page M E S)
        (fun i => post (g i) true)) (operand y a r ⊠ b ⊠ s) =
      operand (run (AdmissibleGate.perm g) y) b s ⊠ a ⊠ r
  pair {x : ℝ → X E} (hx : Straight x)
    (u : ax M E S ⇝ ax M E S) (g : ∀ i, Perm (M i))
    {bm y : X M} {s : X S} {ε}
    (h : square bm y (x 0) (x 1) s (run u (operand bm (x 1) s)) ε)
    {H J : ℝ} (hH : 2 ≤ H) (hJ : 2 ≤ J) :
    let a := dist (x 0) (x 1)
    Focus H J a (dist y (run (AdmissibleGate.perm g) y)) (blur a ε)
      (distance u g bm (x 1) (x H) (x J) s)

/-- Quantitative rectangle law, including limit-extraction kit. -/
def FrameTheory : Prop :=
  ViewLaw.{u} ∧ Extraction.{u} ∧
  ∀ {ι : Type} {m : ValuedScale ι}
    (X : Safe m → Type u) [Wires X] [∀ A, MetricSpace (X A)]
    [IsometricGates X] [∀ A, Space (X A)] [∀ A, CompleteSpace (X A)]
    (M E S : Safe m), FrameLaw X M E S

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Rect
