module

public import OAI.Analysis.Langlands.Square.Basic
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Values
public import OAI.NumberTheory.Langlands.EN.Em.EmitterDefs

/-!
# Data for a meter with sectors

Paper 7, tests-measurements (MT). Candidate displacements/readings
and costs (directly with finite labels). `Bank` means a geometry,
equipped with a map giving emitters of prescribed angular temperature.
Here we define the data only.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open EN Analysis.Langlands.Square

variable {G : Geo finiteKit} {A : AL} {X : L}

abbrev labOf (α : Type) [Finite α] [AddCommGroup α] : AL :=
  ALab.ofFinite α

/-- Displacement, as `disp` but with a probe, no bundling of the label map.
We use probe first to help inference. -/
def miss (r : Em G A) (x : State G X) (f : X → A) : ℝ :=
  disp A ⟨f, True.intro⟩ x r.state

/-- Reading on one candidate. -/
def Sees (r : Em G A) (x : State G X) (f : X → A) : Prop :=
  Emit A ⟨f, True.intro⟩ x r.state

lemma miss_nonneg (r : Em G A) (x : State G X) (f : X → A) :
    0 ≤ miss r x f := dist_nonneg

lemma sees_iff {r : Em G A} {x : State G X} {f : X → A} :
    Sees r x f ↔ miss r x f = 0 :=
  dist_eq_zero.symm

/-- The price objective. -/
def cost (δ : ℝ) (x : State G X) : ℝ :=
  lon x + δ * dist x 0 ^ 2

/-- The capacity of a probe. -/
def cap (δ : ℝ) (r : Em G A) : ℝ :=
  cost δ r.state

abbrev Profile := Angle → ℝ

structure Bank where
  geo : Geo finiteKit
  shade (A : AL) : Profile → Em geo A

/-- Probe on an unbundled finite abelian group. -/
abbrev Probe (B : Bank) (α : Type) [Finite α] [AddCommGroup α] :=
  Em B.geo (labOf α)

/-- Temperature h on set s, zero off s. -/
def patch (s : Cut) (h : ℝ) : Profile := Set.indicator s fun _ => h

/-- Angular screen. Used with s measurable. -/
def Bank.screen (B : Bank) (A : AL) (s : Cut) (h : ℝ) : Em B.geo A :=
  B.shade A (patch s h)

end OAI.NumberTheory.Langlands.WeightMonodromy.MT
