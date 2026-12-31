module

public import OAI.NumberTheory.Langlands.LatticeModifications.VTip
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.EnergyCrop

/-!
# Vertical offers for two-temperature insertion

The cold region uses the full polarization. Each hot region
uses the reserve polarization. They may coincide.
Working in vertical parameter units. Energy is quoted for
arbitrary conversion factor ("depth") to physical units.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point
open Wall AG Insertion

variable {R : Roster} {S : Shape R} {O : Layer S}

def courses {J X : Type*} (cold hot : X) : Option J → X
  | none => cold
  | some _ => hot

structure Potluck (M : Farm O) (J : Type*) where
  tip : Option J → Tip (VDivR M.param)
  peak : VDivR M.param

namespace Potluck

variable {M : Farm O} {J : Type*}
  (p : Potluck M J)

def occurs (y : M.param.Touch) (d : Option J) :=
  ¬ ((p.tip d).map y.eval).Flat

def share (y : M.param.Touch) (d : Option J) :=
  y.eval p.peak - y.eval (p.tip d).apex

structure Valid (L : Option J → EPicR M.special.gd) (credit : Option J → ℝ)
    (cap trim : ℝ) : Prop where
  good (d) : M.VTip (p.tip d) (credit d) (L d) (cap • VDivR.scalar _)
  cold : p.peak = (p.tip none).apex
  trim {y j} : p.occurs y (some j) → y.eval p.peak ≤ trim
  single {y d d'} : p.occurs y d → p.occurs y d' → d = d'

/-- A guaranteed rate, before step and σ factors. -/
def Worth [Fintype J] (L : Option J → EPicR M.special.gd) (credit : Option J → ℝ)
    (c : M.Crop) (target : ℝ) : Prop :=
  ∃ n : Option J → ℝ, target ≤ ∑ d, n d ∧ ∀ d,
    ∀ t ≥ (0:ℝ), ∀ δ ≥ (0:ℝ), 0 ≤ 1 - δ - δ^2 →
    t * (δ * credit d * (1 - δ - δ^2)^c.dim * n d) ≤
      c.delta t (L d) ((p.tip d).lower δ) ((p.tip d).upper δ)

variable {p} [Fintype J] {L : Option J → EPicR M.special.gd} {credit : Option J → ℝ}

lemma Worth.mono {c : M.Crop} {x y} (h : p.Worth L credit c y) (le : x ≤ y) :
    p.Worth L credit c x :=
  h.imp fun _ k => ⟨le.trans k.1,k.2⟩

end Potluck
end OAI.NumberTheory.Langlands.LatticeModifications.Point
