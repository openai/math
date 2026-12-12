module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Definition
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Transport
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Lattice
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.ApproximateImages
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Flag-state assignment language (*Arithmetic estimates*, *p-adic Schanuel*)

Following these manuscripts; project  Also adapting prior
Firefly, and closely related to the DigitWindows interface in development (e.g. use of
Kronecker with the identity for the two copies).

`Lamp` is one simultaneous assignment, with its two length fractions.
`Lights` is the law package intended to interface with applications.

Here, the ultrafilter index type and each finite wire index type are in Type.
Numerical values can land in `Ht` (retaining more precision at infinity).
Lengths in signal units must be multiplied by cap width in Obj or FullBand
length formulas; for size, also measure relative to the lower anchor.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix LimitStates
open scoped Alphabet Kronecker

variable {Ω I J : Type} {u : Ultrafilter Ω}

/-- A frame invertible and tempered in moving coordinates. -/
structure ControlledFrame (K : LogScale u) [Fintype I] [DecidableEq I] (w : I → ℤ)
    (A : Matrix I I (UltraGerm u ℂ)) : Prop where
  unit : IsUnit A
  small : K.log.All .sub ((tilt K w)⁻¹ * A)
  inv : K.log.All .sub (A⁻¹ * tilt K w)

def Pack.low (X Y : Pack u I) : Pack u I := ⟨X.wt, X.flag ⊓ Y.flag⟩

def Pack.high (X Y : Pack u I) : Pack u I := ⟨X.wt, X.flag ⊔ Y.flag⟩

variable [Digit]

/-- Digit position in height group. -/
def rung (S : Scale Ω) (d : Ω → ℤ) : Ht S.U :=
  S.eval fun ω => d ω * Real.log Digit.val

def floorR (B : Batch Ω) (H : Ω → Region) : Ht B.U :=
  rung B.toScale fun ω => (H ω).lo

def ceilR (B : Batch Ω) (H : Ω → Region) : Ht B.U :=
  rung B.toScale fun ω => (H ω).hi

/-- A sufficient signal radius, for absolute weights ≤ M. -/
def horizon (N M : ℕ) : ℝ := Grid.radius N + M + 1

/-- Wide enough for weights in [-M,M]. -/
def Wide (B : Batch Ω) (N M : ℕ) (H : Ω → Region) : Prop :=
  floorR B H ≤ -algebraMap ℝ _ (horizon N M) ∧
  algebraMap ℝ _ (horizon N M) ≤ ceilR B H

/-- Label map dual to the given integral map, applied to both copies. -/
def dual [Fintype J] (H : Ω → Region) (f : Ω → Matrix J I ℤ) :
    ∀ ω, Labels ((H ω).all (J × Bool)) → Labels ((H ω).all (I × Bool)) :=
  fun ω => (H ω).op ((f ω)ᵀ ⊗ₖ (1 : Matrix Bool Bool ℤ))

variable [Arena.Facts] {B : Batch Ω} {t : Therm}

/-- Unframed grid lineup. -/
def lineup (W : Square B t) [Finite I] (d e : I → ℤ) : ComplexBand B t I :=
  FullBand.cfamily fun i => W.node (d i, e i)

/-- Assignment on a sequence of frames. -/
def tableau (W : Square B t) [Finite I] (d e : I → ℤ)
    (A : Ω → Matrix I I ℂ) : ComplexBand B t I :=
  (lineup W d e).wire A

/-- The central square defect with wire scalar `exp (-(k ^ b))`. -/
def hot (K : LogScale B.U) (W : Square B t) (b : ℝ) : Ht B.U :=
  ((W.node (1,1)).dial fun ω => K.height ω ^ b).D (W.node (0,0))

/-- Stability threshold from grid speed parameters. -/
def nonnegativeSpeed (speed : ℕ → ℝ) : ℝ := max (speed 2) 0

/-- One simultaneous assignment on all finite wire types (in Type).
`obj` by canonical restriction. -/
structure Lamp (B : Batch Ω) (t : Therm) where
  ηs : ℝ
  ηa : ℝ
  state {I : Type} [Finite I] : Pack B.U I → ComplexBand B t I

namespace Lamp

def obj (L : Lamp B t) [Finite I] (H : Ω → Region) (X : Pack B.U I) :=
  (L.state X).onBand H

/-- Constant term of the size formula. -/
def form (L : Lamp B t) [Fintype I] (X : Pack B.U I) : ℝ :=
  -(∑ i, (X.wt i : ℝ)) +
  2 * (L.ηs * ht (X.flag 0) +
    (L.ηa-L.ηs) * ht (X.flag 1) + (1-L.ηa) * ht (X.flag 2))

/-- Display on the diagonal. -/
structure Images (K : LogScale B.U) (N : ℕ) (W : Square B t) (L : Lamp B t) : Prop where
  wash {I : Type} [Fintype I] [DecidableEq I]
    {w : I → ℤ} {F : Tape (UltraGerm B.U ℂ) I}
    {d : I → ℤ} (A : Ω → Matrix I I ℂ)
    (h : Fits N F) (hs : Shows F d (matrixGerm B.U A))
    (hp : ControlledFrame K w (matrixGerm B.U A)) :
    L.state (.one w F) =
      tableau W d (fun _ => -(N:ℤ)) A ⊔ (tableau W d (fun _ => -(N:ℤ)) A).conj

  align {I : Type} [Fintype I] [DecidableEq I]
    {w : I → ℤ} {F : Tape (UltraGerm B.U ℂ) I}
    {d e : I → ℤ} (A : Ω → Matrix I I ℂ)
    (h : Fits N F) (hs : Shows F d (matrixGerm B.U A))
    (ht : Shows F e ((matrixGerm B.U A).map (germMap B.U (starRingEnd ℂ))))
    (hp : ControlledFrame K w (matrixGerm B.U A)) :
    L.state (.one w F) = tableau W d e A

structure Mobile (K : LogScale B.U) (N : ℕ) (ξ : Splits) (C : ℝ) (L : Lamp B t) : Prop where
  hover {I : Type} [Fintype I] [DecidableEq I] {X Y : Pack B.U I}
    (hX : X.Valid N) (hY : Y.Valid N) (hw : X.wt = Y.wt)
    (h : ∀ r, ApproximateFlagImage K ξ C r (X.flag r) (Y.flag r) 1) :
    L.state X ≤ L.state Y

  stable {I : Type} [Fintype I] [DecidableEq I] {X Y : Pack B.U I}
    (hX : X.Valid N) (hY : Y.Valid N) (hw : X.wt = Y.wt)
    {D : ℝ} (hD : C < D)
    (h : ∀ r, Nearby K ξ D r (X.flag r) (Y.flag r)) :
    L.state X = L.state Y

  move {I : Type} [Fintype I] [DecidableEq I] {X Y : Pack B.U I}
    (g : Ω → Matrix I I ℂ)
    (hX : X.Valid N) (hY : Y.Valid N)
    (hu : IsUnit (matrixGerm B.U g))
    (hre : (matrixGerm B.U g).map (germMap B.U (starRingEnd ℂ)) = matrixGerm B.U g)
    (hf : ∀ r, push (matrixGerm B.U g) (X.flag r) = Y.flag r)
    (hg : K.log.All .sub (turn K X.wt Y.wt (matrixGerm B.U g)))
    (hi : K.log.All .sub (turn K Y.wt X.wt ((matrixGerm B.U g)⁻¹))) :
    (L.state X).wire g = L.state Y

  pair {I J : Type} [Finite I] [Finite J] {X : Pack B.U I} {Y : Pack B.U J}
    (hX : X.Valid N) (hY : Y.Valid N) :
    L.state (X.pair Y) = (L.state X).ctensor (L.state Y)

structure PreservesFlagLattice (K : LogScale B.U) (N : ℕ) (ξ : Splits) (L : Lamp B t) : Prop where
  meet {I : Type} [Fintype I] [DecidableEq I] {X Y : Pack B.U I}
    (hX : X.Valid N) (hY : Y.Valid N) (hw : X.wt = Y.wt)
    (h : ∀ r, Joint K ξ r X.wt (X.flag r) (Y.flag r)) :
    L.state X ⊓ L.state Y = L.state (X.low Y)

  meet_obj {I : Type} [Fintype I] [DecidableEq I] {X Y : Pack B.U I}
    (hX : X.Valid N) (hY : Y.Valid N) (hw : X.wt = Y.wt)
    (h : ∀ r, Joint K ξ r X.wt (X.flag r) (Y.flag r))
    {H : Ω → Region} {M : ℕ} (hb : InScale M X.wt) (hwid : Wide B N M H) :
    L.obj H X ⊓ L.obj H Y = L.obj H (X.low Y)

  join {I : Type} [Fintype I] [DecidableEq I] {X Y : Pack B.U I}
    (hX : X.Valid N) (hY : Y.Valid N) (hw : X.wt = Y.wt)
    (h : ∀ r, Joint K ξ r X.wt (X.flag r) (Y.flag r)) :
    L.state X ⊔ L.state Y = L.state (X.high Y)

  join_obj {I : Type} [Fintype I] [DecidableEq I] {X Y : Pack B.U I}
    (hX : X.Valid N) (hY : Y.Valid N) (hw : X.wt = Y.wt)
    (h : ∀ r, Joint K ξ r X.wt (X.flag r) (Y.flag r))
    {H : Ω → Region} {M : ℕ} (hb : InScale M X.wt) (hwid : Wide B N M H) :
    L.obj H X ⊔ L.obj H Y = L.obj H (X.high Y)

structure Ranged (N : ℕ) (L : Lamp B t) : Prop where
  maxwell {I : Type} [Finite I] {X : Pack B.U I}
    (hX : X.Valid N) :
    (L.state X).Maxwell

  band {I : Type} [Finite I] (H : Ω → Region) (X : Pack B.U I) :
    (L.obj H X).Band t.l t.u

  length {I : Type} [Fintype I] {X : Pack B.U I}
    {H : Ω → Region} {M : ℕ}
    (hX : X.Valid N) (hb : InScale M X.wt) (hwid : Wide B N M H) :
    (L.obj H X).length -
        (Obj.anchor B (fun ω => Labels ((H ω).all (I × Bool))) t.l).length =
      algebraMap ℝ _ t.width *
        (2 * (Fintype.card I : Ht B.U) * ceilR B H + algebraMap ℝ _ (L.form X))

  cold {I : Type} [Finite I] {X : Pack B.U I}
    {H : Ω → Region} {M : ℕ}
    (hX : X.Valid N) (hb : InScale M X.wt)
    (h : ceilR B H ≤ -algebraMap ℝ _ (horizon N M)) :
    L.obj H X = Obj.anchor _ _ t.l

  warm {I : Type} [Finite I] {X : Pack B.U I}
    {H : Ω → Region} {M : ℕ}
    (hX : X.Valid N) (hb : InScale M X.wt)
    (h : algebraMap ℝ _ (horizon N M) ≤ floorR B H) :
    L.obj H X = Obj.anchor _ _ t.u

  mark {I : Type} [Finite I] (w : I → ℤ) (H : Ω → Region)
    (d : Ω → I × Bool → ℤ)
    (hd : ∀ i, B.AtDigit (fun ω => d ω i) ((w i.1 : ℝ) / 2)) :
    (L.obj H (.one w (std 0))).rep.sq (fun ω =>
      ((H ω).all (I × Bool)).steps (B.arena ω) t (d ω)) = 0

structure Aimed (K : LogScale B.U) (N : ℕ) (L : Lamp B t) : Prop where
  map {I J : Type} [Fintype I] [Fintype J] {X : Pack B.U I} {Y : Pack B.U J}
    (H : Ω → Region) (f : Ω → Matrix J I ℤ)
    (hX : X.Valid N) (hY : Y.Valid N)
    (hf : X.Arrow K Y (matrixGerm B.U f)) :
    Obj.Map (dual H f) (L.obj H Y) (L.obj H X)

structure Strict (K : LogScale B.U) (N : ℕ) (ξ : Splits) (L : Lamp B t) : Prop where
  inj {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {X : Pack B.U I} {Y : Pack B.U J}
    {H : Ω → Region} {M : ℕ} (f : Ω → Matrix J I ℤ)
    (hX : X.Valid N) (hY : Y.Valid N)
    (hf : X.Inj K ξ Y (matrixGerm B.U f))
    (hb : InScale M X.wt) (hb' : InScale M Y.wt) (hwid : Wide B N M H) :
    (L.obj H Y).forward (dual H f) t.u = L.obj H X

  onto {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {X : Pack B.U I} {Y : Pack B.U J}
    {H : Ω → Region} {M : ℕ} (f : Ω → Matrix J I ℤ)
    (hX : X.Valid N) (hY : Y.Valid N)
    (hf : X.Onto K ξ Y (matrixGerm B.U f))
    (hb : InScale M X.wt) (hb' : InScale M Y.wt) (hwid : Wide B N M H) :
    (L.obj H X).back (dual H f) t.l = L.obj H Y

/-- The flag-state law package.
The uniform positive lower bound will be given separately, via `hot_s`. -/
structure Lights (K : LogScale B.U) (N : ℕ) (W : Square B t)
    (ξ : Splits) (C : ℝ) (L : Lamp B t) : Prop
    extends Images K N W L, Mobile K N ξ C L, PreservesFlagLattice K N ξ L, Ranged N L,
      Aimed K N L, Strict K N ξ L where
  nonneg : 0 ≤ L.ηs
  le : L.ηs ≤ L.ηa
  limit : L.ηa ≤ 1
  hot_s : hot K W ξ.s = algebraMap ℝ _ (2 * t.width * L.ηs)
  hot_a : hot K W ξ.a = algebraMap ℝ _ (2 * t.width * L.ηa)

end Lamp

/-- Length under one-wire scaling (defect form), in signal units.
Used for exclusions. -/
def reserve (K : LogScale B.U) (N : ℕ) (W : Square B t) (b : ℝ) : ℝ :=
  (((W.node (N,N)).dial fun ω => K.height ω ^ b).D
    (W.node (-(N:ℤ),-(N:ℤ)))).toReal / t.width

/-- We only use interior points of (0,1) for genericity. -/
def reserveDiscontinuities (K : LogScale B.U) (N : ℕ) (W : Square B t) : Set ℝ :=
  {b | ¬ ContinuousAt (reserve K N W) b}

def Generic (K : LogScale B.U) (N : ℕ) (W : Square B t) (ξ : Splits) : Prop :=
  ξ.s ∉ reserveDiscontinuities K N W ∧ ξ.a ∉ reserveDiscontinuities K N W

/-- Compatibility under merging adjacent slots. -/
structure SimultaneousAssignments (K : LogScale B.U) (N : ℕ) (W : Square B t)
    (C : ℝ) (L : Splits → Lamp B t) : Prop where
  countable : (reserveDiscontinuities K N W).Countable
  lights {ξ} : Generic K N W ξ → (L ξ).Lights K N W ξ C
  tail {I : Type} [Finite I] {X : Pack B.U I} {ξ ζ : Splits}
    (hX : X.Valid N) (hξ : Generic K N W ξ) (hζ : Generic K N W ζ)
    (he : X.flag 1 = X.flag 2) (h : ξ.s = ζ.s) :
    (L ξ).state X = (L ζ).state X
  head {I : Type} [Finite I] {X : Pack B.U I} {ξ ζ : Splits}
    (hX : X.Valid N) (hξ : Generic K N W ξ) (hζ : Generic K N W ζ)
    (he : X.flag 1 = X.flag 0) (h : ξ.a = ζ.s) :
    (L ξ).state X = (L ζ).state (.two X.wt (X.flag 0) (X.flag 2))

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
