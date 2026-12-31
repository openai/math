module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Studio
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Toll
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Salary
public import OAI.NumberTheory.Langlands.Meter.Basic

/-!
# Ledger: the central moment labels

`LeafBox Λ w` is the external tags together with measured symmetric forms
`g` in (11,22,12) convention **not** Spindle.Triple convention.

Scaled degrees are in rank units (word has rank one). Read costs or
fees on post-graded Studio cuts by integrating these labels against
the restricted meter.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open Entangle Var MeasureTheory Reactor
open scoped Ac

/-- Tags and measured forms (11,22,12). -/
abbrev LeafBox (Λ : Type) (w : Tree) := (w.pos → Λ) × (w.pos → Mat3)

namespace LeafBox

variable {Λ : Type} {w v : Tree}

def sub (f : v.pos → w.pos) (x : LeafBox Λ w) : LeafBox Λ v :=
  (x.1 ∘ f, x.2 ∘ f)

def g (x : LeafBox Λ w) : Mat3 :=
  ∑ i, x.2 i

def ofToll (A : Matrix (Fin 2) (Fin 2) ℤ) : Mat3 :=
  ![A 0 0, A 1 1, A 0 1]

def T (τ : BaseToll Λ) (x : LeafBox Λ w) : Mat3 :=
  ∑ i, ofToll (τ (x.1 i))

end LeafBox

variable {M : ModeAlg} {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C] [Tensor C]

structure Ledger (Λ : Type) [MeasurableSpace Λ] (Z : C) where
  meter (w : Tree) (c : Col) : Meter (Studio.cut Z w c) (LeafBox Λ w)

namespace Ledger

variable {Λ : Type} [MeasurableSpace Λ] {Z : C} (l : Ledger Λ Z)

def cell (w : Tree) (ℓ : w.pos → Λ) : Sb (w.eval Z) :=
  (l.meter w .one).cell {x | x.1 = ℓ}

abbrev measure (w : Tree) : Measure (LeafBox Λ w) := (l.meter w .one).measure

/-- Calibration moments for Gram. -/
structure Calibrated (a : ℝ) (τ : BaseToll Λ) : Prop where
  symm (ℓ) : (τ ℓ).IsSymm
  second (w i) : MemLp (fun x ↦ x.g i) 2 (l.measure w)
  mean_g (w i) : ∫ x, x.g i ∂(l.measure w) = 0
  mean_T (w i) : ∫ x, x.T τ i ∂(l.measure w) = 0
  dt (w) : ∫ x, det3 (x.T τ) ∂(l.measure w) = 0
  cov (w) (i j : Fin 3) : ∫ x, x.g i * x.T τ j ∂(l.measure w) =
    if i ≠ j then 0 else if i = 2 then (Fintype.card w.pos * a) / 2 else Fintype.card w.pos * a

structure Valid (s : Studio M Z) : Prop where
  regular (w c P) : s.reg w c ((l.meter w c).cell P)
  flat (w c p P) : (s.d w c p).deg ((l.meter w c).cell P) = 0
  splits {w c K} : s.reg w c K → (l.meter w c).Splits K
  prod (w c d P) :
    (l.meter w (c.plus d)).cell P = ((l.meter w c).cell P).prod ((l.meter w d).cell P)
  reindex {w v : Tree} (f : w.pos ≃ v.pos) (c) {P : Set (LeafBox Λ w)} :
    MeasurableSet P →
    (l.meter v c).cell (LeafBox.sub f ⁻¹' P) =
      (c.iso (Tree.reindex f _)).hom.push ((l.meter w c).cell P)
  cylinder {w} (v) (c) {P : Set (LeafBox Λ w)} :
    MeasurableSet P →
    (l.meter (w.pair v) c).cell (LeafBox.sub Sum.inl ⁻¹' P) =
      Studio.cyl v ((l.meter w c).cell P)

def cost (β : ℝ) (w : Tree) (σ : Bool) : ℝ :=
  salaryCost (l.measure w) β σ 1 LeafBox.g

def repeatTest (w : Tree) (Y : Test₂) : Test w.channel :=
  fun a => (Y a).submatrix Prod.snd Prod.snd

/-- Price formula on regular cuts. Gives the measure too. -/
structure Salaried (s : Studio M Z) (w : Tree) (c : Col)
    (d : Chart (Studio.cut Z w c) (Fin 2)) : Prop where
  common : d.reg = s.reg w c
  wage {K} (h : s.reg w c K) : ∃ ν : Measure (LeafBox Λ w),
    (∀ P, MeasurableSet P → ν P = ENNReal.ofReal (rk (K ⊓ (l.meter w c).cell P))) ∧
    ∀ Y, d.deg K Y = (s.d w c 1).deg K (repeatTest w Y) + ∫ x, read3 x.g Y ∂ν

end Ledger

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
