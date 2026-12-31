module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Projector
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Frost

/-!
# Masks for heated projectors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

open Terrain Supply Rates _root_.Filter _root_.Topology EN

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {b : Col} {f : Face} {t : Tuner}
  {D : Dress} {m : Micro}

structure Torch (S : FieldSetup F) (D : Dress) (m : Micro)
    extends Projector S D m where
  level : R.Levels

namespace Torch

variable (T : Torch S D m) (s : ℝ)

abbrev setup (B : Backdrop) (t : Tuner) : Setup B.rates t S.chassis s :=
  ⟨_, _, T.R, T.hire, T.level, T.g⟩

abbrev mass (i : T.g.Color) := T.g.mass m (some i)

def loss (i : T.g.Color) : ℝ := T.mass i * s ^ (-2:ℝ)

def Cheap (i : T.g.Color) : Prop :=
  s^5 ≤ T.mass i ∧ ∀ j : T.g.Part (some i), Real.exp (T.hire.recut j).val ≤ s

def Aux (i : T.g.Color) : Prop :=
  T.Cheap s i ∧ ∀ j : T.g.Part (some i), T.R.summand j.val.1 ≠ none

def Main (i : T.g.Color) : Prop :=
  T.Cheap s i ∧ ∃ M : Finset (T.g.Part (some i)),
    T.mass i * s ^ (-0.05:ℝ) ≤ ∑ j ∈ M, T.R.wt m j.val.1 ∧
    ∀ j ∈ M, T.level j = 0 ∧ T.R.summand j.val.1 = none

structure Sealed (B : Backdrop) (t : Tuner) : Prop where
  fits : (T.setup s B t).Fits
  fire : (∃ i, T.Aux s i) ∨ ∃ e : Fin (cinderCount S s) ↪ T.g.Color, ∀ i, T.Main s (e i)

abbrev request (N : T.Lights f) : Request S f (D.take.stock Badge.chip m) :=
  .heat (T.shoot N) s T.level

end Torch

abbrev Capsids (S : FieldSetup F) (D : Dress) (f : Face) :=
  ∀ {m} (T : Torch S D m), T.Lights f

variable [GenericKit.{0}] [VelocityKit.{0}]

namespace Antenna

variable (a : Antenna S B b f t)

def Protected (s : ℝ) (N : Capsids S D f) : Prop :=
  ∀ᶠ i in a.s.U.f, ∀ c : a.Center i, a.On i c →
    ∀ T : Torch S D (a.s.m D i), T.Sealed s B t → a.Shields c (T.request s (N T))

/-- Sparse and ready. Every net element is a lamp; in particular its film uses
the actual path there on **all** slots. -/
structure Glows (h : a.s.Wears D) {i} (c : a.Center i)
    (T : Torch S D (a.s.m D i)) (s : ℝ) (N : T.Lights f) : Prop where
  fine : (T.shoot N).Fine (o := a.ear i) c (T.setup s B t).band (Rates.cap s) (body s)
  lamp (k : T.g.Color) (j : (N k).Idx) :
    (N k).loss j = T.loss s k ∧
    ∃ g ∈ a.s.blot.mask, (N k).film c j =
      T.hire.film (a.s.music D i (a.lamp c h g))

def Bright (h : a.s.Wears D) (s : ℝ) (N : Capsids S D f) : Prop :=
  ∀ᶠ i in a.s.U.f, ∀ c : a.Center i, a.On i c →
    ∀ T : Torch S D (a.s.m D i), T.Sealed s B t → a.Glows h c T s (N T)

def TorchMasks (a' : Antenna S B b f t) : Prop :=
  ∀ᶠ s in atTop, ∀ {D : Dress} (h : a.s.Wears D), a'.s.Wears D →
    ∃ N : Capsids S D f, a.Protected s N ∧ a'.Protected s N ∧ a.Bright h s N

end Antenna
end OAI.NumberTheory.Langlands.LatticeModifications.Point
