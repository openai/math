module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Definition
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Grade

/-!
# Band positions and the step-shaped profile

*Arithmetic estimates* §§G8/L2, including
* endpoint rounding and normalized lengths (L14038–47)
* terminology 'standard profile': equivalence of the various
  formulations with bands literally on one side or the other,
  bands asymptotically so, grading at the cut,
  and the step-shaped gain formula with purity (on all
  bands with bounded endpoints).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Filter LimitStates OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Topology
open scoped Alphabet

section

variable [Digit] {α : Type}

/-- Endpoints varying in a bounded range along f. -/
def Grid.Bracket (s : Scale α) (f : Filter α) (J : α → Region) : Prop :=
  ∃ C, ∀ᶠ i in f,
    |s.weight i * ((J i).lo * Real.log Digit.val)| ≤ C ∧
    |s.weight i * ((J i).hi * Real.log Digit.val)| ≤ C

variable [Arena.Facts] {B : Batch α} {t : Therm} {I : Type} [Finite I]

namespace FullBand

open Grid (Bracket)

/-- On bands with macroscopic end positions on one side
of θ or the other. -/
def Sides (a : FullBand B t I) (θ : ℝ) : Prop :=
  ∀ ⦃J l u⦄, B.Box J l u →
    (u ≤ θ → a.onBand J = Obj.anchor _ _ t.l) ∧
    (θ ≤ l → a.onBand J = Obj.anchor _ _ t.u)

/-- On all bands on one side or the other of a literal cut at j,
with digit j itself on the right. Take f = B.U for ultrafilter
conditions or f = ⊤ for everywhere conditions. -/
def Literal (a : FullBand B t I) (f : Filter α) (j : α → ℤ) : Prop :=
  ∀ J, Bracket B.toScale f J →
    ((∀ᶠ i in f, ∀ d, (J i).lo ≤ d → d < (J i).hi → d < j i) →
      a.onBand J = Obj.anchor _ _ t.l) ∧
    ((∀ᶠ i in f, ∀ d, (J i).lo ≤ d → d < (J i).hi → j i ≤ d) →
      a.onBand J = Obj.anchor _ _ t.u)

/-- On all bands: grade at j to see the anchor pieces. -/
def Stripes (a : FullBand B t I) (j : α → ℤ) : Prop :=
  ∀ J, Bracket B.toScale B.U J →
    let e := fun i => (((J i).all I).cut fun _ => j i).split
    let z := a.onBand J
    z.gradeQ e = Obj.anchor _ _ t.l ∧
    z.gradeK e = Obj.anchor _ _ t.u ∧
    z.length = (z.gradeQ e).length + (z.gradeK e).length

end FullBand

namespace Grid

/-- Move both endpoints by o(r), in positions. -/
def Grain (s : Scale α) (J J' : α → Region) : Prop :=
  Tendsto (fun i => s.weight i * (((J' i).lo : ℝ) - (J i).lo)) s.U (𝓝 0) ∧
  Tendsto (fun i => s.weight i * (((J' i).hi : ℝ) - (J i).hi)) s.U (𝓝 0)

structure BandRules (a : FullBand B t I) : Prop where
  sides {j : α → ℤ} {θ} (hj : B.AtDigit j θ) :
    a.Profile θ ↔ a.Sides θ
  literal {j : α → ℤ} {θ} (hj : B.AtDigit j θ) {f : Filter α} (hf : (B.U : Filter α) ≤ f) :
    a.Profile θ ↔ a.Literal f j
  stripes {j : α → ℤ} {θ} (hj : B.AtDigit j θ) :
    a.Profile θ ↔ a.Stripes j
  move {J J'} (h : Grain B.toScale J J') :
    (a.onBand J).length - (Obj.anchor B (fun i => Labels ((J i).all I)) t.l).length =
    (a.onBand J').length - (Obj.anchor B (fun i => Labels ((J' i).all I)) t.l).length

end Grid

end

namespace Grid

class StepProfileLaws : Prop where
  apparatus : Arena.Facts
  bracket [Digit] {α : Type} (s : Scale α) (J : α → Region) :
    Bracket s s.U J ↔ ∃ l u, s.Box J l u
  grain [Digit] {α : Type} {s : Scale α} {J : α → Region} {l u}
      (box : s.Box J l u) (J' : α → Region) :
    Grain s J J' ↔ s.Box J' l u
  rules [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] {t : Therm} {I : Type} [Finite I]
    (a : FullBand B t I) : BandRules a

attribute [instance] StepProfileLaws.apparatus

end Grid

end OAI.NumberTheory.Transcendence.PeriodBounds
