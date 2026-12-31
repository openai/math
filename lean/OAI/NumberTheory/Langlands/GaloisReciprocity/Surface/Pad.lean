module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Sampling
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Age
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pixel
public import OAI.Probability.Langlands.ProbabilityDefs

/-!
# Depth activation pad

Specifications used for activating tables in P8 angular synthesis.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Surface

open Probability.Langlands

open Tiles

variable {K : Sky} {S : Static} (F : Surface K S) {L : Shape K}

/-- Read [-b,b] as [0,1]. -/
def fractional {A} (b : ℝ) (x : S.Flag A) : S.Flag A :=
  (x.addConst b).scale ((2*b)⁻¹)

/-- Slot predicate encoding a table of static flags by depth. -/
def ignition {A} (p : Pixel L) (b : ℝ) (f : p.pane → S.Flag A) : (F.slot L).Cut A :=
  (F.age L + p.paint F (fun i => fractional b (f i))).ge 0

/-- Mean-preserving contraction from tables to the board. `b` fixes
the scale. Unbounded table scores allowed. -/
structure Brake (p : Pixel L) (b : ℝ) where
  apply {A} : (p.pane → S.Flag A) → F.board.Flag A
  apply_eq {A} (f : p.pane → S.Flag A) (h : ∀ i, (f i).InRange (-b) b) :
    apply f = F.out b (F.ignition p b f)
  budget {A} (f : p.pane → S.Flag A) :
    F.fuel (F.ignition p b f) ≤
      ↑((∑ i, (p.shape i).energy) + 2 * L.mass * L.otherMass : ℝ)
  run {A B} (q : Port A B) (f : p.pane → S.Flag A) :
    apply (fun i => S.run q (f i)) = F.board.run q (apply f)
  const {A} (x : S.Flag A) : apply (fun _ => x) = F.board.play x
  add {A B C} {q : Port A C} {r : Port B C} (ha : q.Apart r)
      (f : p.pane → S.Flag A) (g : p.pane → S.Flag B) :
    apply (fun i => S.run q (f i) + S.run r (g i)) =
      F.board.run q (apply f) + F.board.run r (apply g)
  addConst {A} (f : p.pane → S.Flag A) (t : ℝ) :
    apply (fun i => (f i).addConst t) = (apply f).addConst t
  mono {A} : Monotone (@apply A)
  mean {A} (f : p.pane → S.Flag A) : (apply f).mean = (p.paint F f).mean
  call_le {A} (f : p.pane → S.Flag A) (t : ℝ) :
    callPayoff (apply f).law t ≤ callPayoff (p.paint F f).law t
  d1_le {A} (f g : p.pane → S.Flag A) :
    (apply f).d1 (apply g) ≤ (p.paint F f).d1 (p.paint F g)
  dist_le {A} (f g : p.pane → S.Flag A) :
    dist (apply f) (apply g) ≤ dist (p.paint F f) (p.paint F g)

/-- Tables can be depth-activated as in §72.6. -/
def Pad : Prop :=
  ∀ ⦃L : Shape K⦄, L.Active → ∀ p : Pixel L, (∀ i, (p.shape i).Regular) →
    ∀ b : ℝ, 0 < b → Nonempty (F.Brake p b)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Surface
