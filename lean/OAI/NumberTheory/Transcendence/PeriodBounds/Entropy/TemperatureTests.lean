module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.AuxiliaryLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.Rescaling

/-!
# Temperature and control tests

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Arena

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped Alphabet unitInterval NNReal

open Equiv

/-- Add to the intermediary label, leaving the control and target unchanged. -/
def send {X Y : Type} [AddCommGroup Y] (f : X → Y) : Perm ((X × Y) × Y) :=
  (shear fun p => f p.1).symm

/-- Add intermediary label to target. -/
def receive (X Y : Type) [AddCommGroup Y] : Perm ((X × Y) × Y) :=
  let e := prodComm (X × Y) Y
  (e.trans (byKey fun v => (Equiv.refl X).prodCongr (Equiv.addRight v))).trans e.symm

/-- Closed, convex, stable under W disks, even varying temperature cap. -/
structure StableCap [Digit] {A : Arena} {X : Type} (P : ℝ → A X → Prop) : Prop where
  closed : IsClosed {p : ℝ × A X | P p.1 p.2}
  convex (t : I) {k l x y} (hx : P k x) (hy : P l y) :
    P ((1 - (t:ℝ))*k + t*l) (chord x y t)
  disk (u : C(Circle,ℝ)) (v : C(Circle,A X))
      (h : ∀ z, P (u z) (v z)) {z : ℂ} (hz : z ∈ Metric.closedBall 0 1) :
    P (fill u z) (fill v z)

structure TemperatureControl : Prop where
  /-- All control laws, including shear test and exact two-anchor formula. -/
  laws [Digit] : ControlLaw
  cold [Digit] {A : Arena} {X : Type} :
    StableCap (A := A) (X := X) Lower
  hot [Digit] {A : Arena} {X : Type} [AddCommGroup X] :
    StableCap (A := A) (X := X) Upper
  controls [Digit] {A : Arena} [A.FlagInterpolation] {X Y : Type} [Alphabet Y] {l : ℝ} {x : A X}
      (hx : Lower l x) (f : X → Perm Y) :
    run (byKey f) (x ⊠ A.anchor Y l) = x ⊠ A.anchor Y l
  padding [Digit] (X Y : Type) [Alphabet X] [Alphabet Y] :
    Alphabet (X × (Y × Fin (Digit.val^3))) ∧
    8 ≤ Nat.card (X × (Y × Fin (Digit.val^3)))
  relay {X Y : Type} [AddCommGroup Y] (f : X → Y) :
    ((((send f).trans (receive X Y)).trans (send f).symm).trans (receive X Y).symm) =
    (shear f).symm.prodCongr (Equiv.refl Y)
  joint [Digit] {A : Arena} {X Y : Type} [AddCommGroup Y] (f : X → Y)
      (x : A (X × Y)) (p : A Y)
      (hs : run (send f) (x ⊠ p) = x ⊠ p) (hr : run (receive X Y) (x ⊠ p) = x ⊠ p) :
    run (shear f).symm x = x
  zeroTest [Digit] {A : Arena} {X Y : Type} [AddCommGroup Y] (f : X → Y) {l u : ℝ}
      {x : A X} {y : A Y} (hx : Lower l x) (hy : Upper u y) (h : l ≤ u) :
    defect f x y = 0 ↔ run (shear f) (x ⊠ y) = x ⊠ y
  bracket [Digit] {A : Arena} {X : Type} [Alphabet X] [AddCommGroup X] {l u : ℝ}
      {x : A X} (hx : Caps l u x) : D (A.anchor X l) x = 0 ∧ D x (A.anchor X u) = 0
  taps (b : ℝ) {k s t : ℝ} (hk : 0 ≤ k) (h : t ≤ s) :
    Set.Icc b (k*t) ⊆ Set.Icc b (k*s)
  pair [Digit] (A : Arena) (X : Type) [Alphabet X] [AddCommGroup X] {s t : ℝ} (h : t ≤ s) :
    run (shear id).symm (A.anchor X s ⊠ A.anchor X t) = A.anchor X s ⊠ A.anchor X t ∧
    D (A.anchor X t) (A.anchor X s) = 0
  compare [Digit] {A : Arena} {X Y : Type} [Alphabet X] [Alphabet Y]
      {M : Type 1} [MetricSpace M] [Space M] [CompleteSpace M]
      {i : A (X × Y) → M} (hi : Isometry i) (x : A X) (y : A Y) (s : ℝ≥0) :
    let r := (A.readRay Prod.snd).map hi
    let a := i (x ⊠ A.shift y (-s))
    let b := i (x ⊠ y)
    r.speed ^ 2 = width Y ∧
    r.flow s a = b ∧
    ∀ p : M, dist p b ^ 2 ≤ dist p a ^ 2 + (s:ℝ)^2 * width Y + 2*s*(r.bus p - r.bus a)
  test : Surface
  shift [Digit] {A : Arena} {X Y : Type} (e : X ≃ Y) (x : A X) (t : ℝ) :
    run e (A.shift x t) = A.shift (run e x) t

end OAI.NumberTheory.Transcendence.PeriodBounds.Arena
