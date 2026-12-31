module

public import OAI.Optimization.Langlands.Thermal.Climate
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import OAI.NumberTheory.Langlands.ScoreTensorGrid

/-!
# Heat functional and interface of the maximizing game

The game gives admissible balanced states at each mesh. Each state can
extend by an independent probe, remaining admissible; on the new state
the increase in heat caused by a perturbation on the fresh factor has
a quadratic bound.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators

universe u

namespace OAI.Optimization.Langlands.Thermal

open NumberTheory.Langlands

variable {C : Climate}
variable {L M K : Type*}
variable [CompleteLattice L] [Ranked L] [CutOK L]
variable [CompleteLattice M] [Ranked M] [CutOK M]
variable [CompleteLattice K] [Ranked K] [CutOK K]

theorem mono_dye (a : ℝ) : Monotone (fun x => Real.exp (a * x) / a) := by
  intro x y h
  rcases le_total 0 a with ha | ha
  · exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ha)) ha
  · simp only [div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h ha))
      (inv_nonpos.mpr ha)

def dye (a : ℝ) (X : Score L) : Score L := X.map _ (mono_dye a)

/-- Exponential leg mass, restricted to a cut. -/
def mass (a : ℝ) (X : Score L) (x : L) : ℝ := a * (dye a X).pair (Score.ind x)

@[ext] structure Legs (C : Climate) (L : Type*) [CompleteLattice L] where
  X : C.Leg → Score L
  bounded (l) : (X l).Bounded

namespace Legs

variable (F : Legs C L)

def μ (l : C.Leg) (x : L) : ℝ := mass (C.a l) (F.X l) x

def out (x : L) : ℝ := 𝔼 i, F.μ (some i) x

/-- Price, lower envelope, heat. -/
def price (z : ℝ) (x : L) : ℝ :=
  Real.exp (z / C.r) * F.μ none x + Real.exp (-z / C.θ) * (F.out ⊤ - F.out x)

def low (z : ℝ) : ℝ := ⨅ x, F.price z x

def heat : ℝ := ∫ z, F.low z

def Wins (z : ℝ) (x : L) : Prop := ∀ y, F.price z x ≤ F.price z y

def gap (x : L) : ℝ := F.μ none x - F.out x

/-- Replace endpoints by one flag. -/
def fuse {Y : Score L} (hY : Y.Bounded) : Legs C L where
  X | none => F.X none | some _ => Y
  bounded | none => F.bounded none | some _ => hY

theorem tensor_bounded (e : IndepPair L M K) (G : Legs C M) (l : C.Leg) :
    (e.tensor (F.X l) (G.X l)).Bounded := by
  exact (F.bounded l).tensor _ (G.bounded l)

def tensor (e : IndepPair L M K) (G : Legs C M) : Legs C K where
  X l := e.tensor (F.X l) (G.X l)
  bounded := F.tensor_bounded e G

def scale (t : ℝ) : Legs C L where
  X l := (F.X l).scale t
  bounded l := (F.bounded l).scale t

/-- Shift leg scores. -/
def shift (k : C.Leg → ℝ) : Legs C L where
  X l := (F.X l).addConst (k l)
  bounded l := (F.bounded l).addConst (k l)

end Legs

def Probe.legs (P : Probe C) : Legs C P.L where
  X := P.G
  bounded := P.bounded

/-- Admissibility constraints at mesh width w. -/
structure Legs.Balanced (F : Legs C L) (w : ℝ) : Prop where
  unit : F.μ none ⊤ = 1
  front : F.Wins 0 ⊥
  back : F.Wins (-w) ⊤
  cover : ∃ (Y : Score L) (hY : Y.Bounded), (∀ i, F.X (some i) ≤ Y) ∧
    (F.fuse hY).heat ≤ Real.exp (C.p + 1)

structure Court (C : Climate) where
  L : Type u
  [lat : CompleteLattice L]
  [ranked : Ranked L]
  [ok : CutOK L]
  F : Legs C L

attribute [instance] Court.lat Court.ranked Court.ok

structure Play (P : Probe.{u} C) (η w : ℝ) (A B : Court.{u} C) where
  e : IndepPair A.L P.L B.L
  blank : B.F = A.F.tensor e (P.legs.scale 0)
  test (s : ℝ) : s ∈ Set.Icc 0 η →
    (A.F.tensor e (P.legs.scale s)).heat ≤ Real.exp ((1/2 + C.ε) * s^2 + w)

structure Arena (P : Probe.{u} C) (η w : ℝ) where
  states : Set (Court.{u} C)
  live : states.Nonempty
  balanced : ∀ A ∈ states, A.F.Balanced w
  play : ∀ A ∈ states, ∃ B ∈ states, Nonempty (Play P η w A B)

def Probe.Games (P : Probe C) : Prop :=
  ∃ η > 0, ∀ w ∈ Set.Ioc 0 1, Nonempty (Arena P η w)

def GameTheorem : Prop :=
  ∀ (C : Climate) (P : Probe.{u} C), P.Tested → P.Games

end OAI.Optimization.Langlands.Thermal
