module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.PageTensor
public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Pigments on pages

We will instantiate pigments in two ways:
* in the arithmetic's constant wires: ordinary sections with a tape kernel;
* in a point's specialization category: reduced jets with a kernel grade.
These are linked by a supply, from the first to the second.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Quill

open ArithmeticIntersections Arith Filter
open scoped Ac Topology

variable {R : Arith} {C : Ac.{0}} [Tensor C] (q : Quill R C)
  [Abel C] [Measured C] {E : Ac.{0}} [Tensor E] [Abel E] [Measured E]

structure Pigment (i : TFun C E) where
  B : E
  L : AF q.D E
  e (a : q.D) : Mor (L a) (i (q.P a) ⊗ₒ B)
  mono (a : q.D) : (e a).Monic
  nat {a b : q.D} (f : Mor a b) :
    L.map f ≫ₐ e b = e a ≫ₐ (i.map (q.P.map f) ▷ₐ B)

abbrev Ink := q.Pigment (TFun.id C)

variable {q} {i : TFun C E}

/-- Adding a spectator wire on the left. -/
def Mixed (p : q.Ink) : Prop :=
  ∀ (X : C) (a : q.D),
    (p.e (q.J X ⊗ₒ a) ≫ₐ (tAssoc X (q.P a) p.B).hom).range = (X ◁ₐ p.e a).range

def Bill (ρ : ℝ) (p : ℕ → q.Ink) : Prop :=
  ∀ {a b : q.D} (f : Mor a b) {M : R.C} [IsTorsion M] {r : Mor (q.U b) M},
    ExactA (q.U.map f) r → r.Epic →
    Tendsto (fun n => len C (((p n).L.map f).range.quot)) atTop (𝓝 (ρ * R.deg M))

/-- A family of ordinary inks with the asymptotic torsion cost. -/
structure Well (q : Quill R C) (ρ : ℝ) where
  ink : ℕ → q.Ink
  mixed n : Mixed (ink n)
  bill : Bill ρ ink

variable (p : q.Ink) (s : q.Pigment i)

/-- A link between pigments; `give` is automatically natural. -/
structure Stroke where
  tint : Mor (i p.B) s.B
  give (a : q.D) : Mor (i (p.L a)) (s.L a)
  stamp (a : q.D) :
    give a ≫ₐ s.e a = i.map (p.e a) ≫ₐ (i.mul (q.P a) p.B).inv ≫ₐ (_ ◁ₐ tint)

structure Supply (s : q.Pigment i) (ρ : ℝ) where
  well : Well q ρ
  stroke n : Stroke (well.ink n) s
  full (a : q.D) :
    Tendsto (fun n => (len E).rk ((stroke n).give a)) atTop (𝓝 (len E (s.L a)))

end OAI.NumberTheory.Langlands.FundamentalCurve.Quill
