module

public import OAI.ArithmeticGeometry.Langlands.Adic.Drift
public import OAI.NumberTheory.Langlands.WeightMonodromy.WChip.Paint
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Slide

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open EN ArithmeticGeometry.Langlands.Adic MT Analysis.Langlands.Square MeasureTheory
open scoped Ac

variable (Ω : Type) {p : ℕ} [Fact p.Prime]

/-- A passive graph probe at one level.

`analytic j i` is the predicate `d.T.AinfFn (fun x => coeff x j i)` by definition.
-/
structure Probe (d : Drift p) where
  T : Type
  S : Type
  [finiteT : Finite T]
  [finiteS : Finite S]
  [addT : AddCommGroup T]
  [addS : AddCommGroup S]
  [powT : PPow p T]
  page : Ω ≃ T × S
  I : Type
  J : Type
  [finI : Fintype I]
  [finJ : Fintype J]
  level : ℝ
  stripe : SimpleFunc Xi I
  coeff : d.T.X → J → I → AinfC p
  v : J → S →+ T
  analytic : ∀ j i n r, (fun x => ((coeff x j i).coeff n).val.val r) ∈ d.T.R

namespace Probe

attribute [instance] finiteT finiteS addT addS powT finI finJ

variable {Ω} {d : Drift p} (k : Probe Ω d)

/-- Reset level and stripes. Useful at a rescaled temperature. -/
def retune (s : ℝ) (σ : SimpleFunc Xi k.I) : Probe Ω d :=
  { k with level := s, stripe := σ }

/-- Probe for use at temperature multiplied by z (>0). -/
def zoom (z : ℝ) : Probe Ω d :=
  k.retune (k.level + Real.log z) (k.stripe.comp _ (back (Real.log z)).measurable)

/-- Relabel coordinates to chart. -/
def gate [Finite Ω] [Nonempty Ω] :
    Lab.Gate (.ofFinite Ω) (.ofFinite (k.T × k.S)) :=
  ⟨k.page, trivial⟩

variable [Env] {G : Geo finiteKit} [Control G] [Split G]
  (C : WChip G p .base k.level)

local notation "cell" => G.socket.cell

def arrow (x : d.T.X) : Mor (cell k.T) (cell k.S) :=
  ∑ j, C.paint k.stripe k.T (k.coeff x j) ≫ₐ G.socket.castMap (k.v j)

/-- Graph idempotent in canonical socket cell. -/
def matrix (x : d.T.X) : Mor (cell (k.T × k.S)) (cell (k.T × k.S)) :=
  G.socket.castMap (.inl _ _) ≫ₐ
    (G.socket.castMap (.fst _ _) + (k.arrow C x ≫ₐ G.socket.castMap (.snd _ _)))

/-- Graph point in chart coordinates. -/
def point (x : d.T.X) (t : ℝ) : State G (.ofFinite (k.T × k.S)) :=
  (G.socket.view t ((G.socket.wireFor k.T).prod (G.socket.wireFor k.S))
    ((G.socket.W.dual t).graphSb ((G.socket.W.eval t).map (k.arrow C x)))).state

variable [Finite Ω] [Nonempty Ω]

/-- Graph point in original coords. -/
def ray (x : d.T.X) (t : ℝ) : State G (.ofFinite Ω) :=
  push k.gate.symm (k.point C x t)

/-- Indistinguishable under zoom within a temperature budget. -/
def Same (D : ℝ) (x y : d.T.X) : Prop :=
  ∀ t ∈ Set.Icc 0 D, ∀ z : ℝ, 0 < z →
    ∀ {G : Geo finiteKit} [Control G] [Split G]
      (C : WChip G p .base (k.zoom z).level),
      (k.zoom z).ray C x (t * z) = (k.zoom z).ray C y (t * z)

end Probe

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
