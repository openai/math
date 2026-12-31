module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full

/-!
# Placing packets by mixer
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} {ι : Type}

/-- Square window for localization. -/
abbrev deck (v : R.Place) := v.reduce (-1) 1

/-- Family of blocks, local to one place. Think arcs on a circle.
Rows onto blocks have right inverses and are mutually orthogonal
with those sections. Missing mass allowed. -/
structure Wall (v : R.Place) (E : R.Bundle) where
  Block : Type
  [fin : Fintype Block]
  dst : Block → R.Bundle
  row (r : Block) : Mor (deck v E.obj) (deck v (dst r).obj)
  back (r : Block) : Mor (deck v (dst r).obj) (deck v E.obj)
  self (r) : back r ≫ₐ row r = aid _
  other {r s} : r ≠ s → back r ≫ₐ row s = 0

attribute [instance] Wall.fin

def Wall.mass {v : R.Place} {E : R.Bundle} (w : Wall v E) :=
  ∑ r, (w.dst r).rank

variable [Coherent R] {p : ι → R.Place} {E : R.Bundle}

/-- Packet x admits loader at fee c or lower: integral arrow hitting the packet,
killed outside the footprint h on every window. -/
def Loads (w : ∀ i, Wall (p i) E)
    (h : ∀ i, (w i).Block → Prop) (x : E.Cut) (c : ℝ) : Prop :=
  ∃ (D : R.Bundle) (f : Mor D.obj E.obj) (a : ℝ),
    D.hn = Score.constant a ∧ -c ≤ a ∧ (D.map E f).range = x ∧
    ∀ i r, ¬h i r → (deck (p i)).map f ≫ₐ (w i).row r = 0

/-- Cheap in a joins-stable sense. -/
def Credit (E : R.Bundle) (t : ℝ) (x : E.Cut) : Prop :=
  ∀ y, E.degree.net t y ≤ E.degree.net t (x ⊔ y)

/-- Combine score flags across places. -/
structure Mixer (p : ι → R.Place) where
  put {X : Reg R} : (ι → BS X) → BS X

namespace Mixer

variable [NeutralTensor R]

/-- Place all packets at once, for fixed row budgets. -/
def Projects (M : Mixer p) {A X : Reg R} (Y : BS (A ⊗ᵣ X))
    (w : ∀ i, Wall (p i) A.b)
    (U : ∀ i, (w i).Block → BS X) : Prop :=
  ∀ (F : ι → BS X) (_ : ∀ i, (F i).s.InRange (-1) 1)
    (h) (_ : ∀ i r, h i r → (F i).s ≤ (U i r).s)
    (x : A.Cut) (c : ℝ) (_ : Loads w h x c) (t : ℝ),
      x.tensor ((M.put F).s.ge t) ≤ Y.s.ge (t - c) ∧
      Credit (A ⊗ᵣ X).b (t - c - 1) (x.tensor ((M.put F).s.ge t))

structure Good [Fintype ι] (M : Mixer p) : Prop where
  mono {X : Reg R} {F G : ι → BS X} :
    (∀ i, (F i).s ≤ (G i).s) → (M.put F).s ≤ (M.put G).s
  mean {X : Reg R} (F : ι → BS X) :
    (M.put F).mean = ∑ i, (p i).weight * (F i).mean
  mv {X Y : Reg R} (F : ι → BS X) (e : Link X Y) :
    M.put (fun i => (F i).mv e) = (M.put F).mv e
  tensor {X Y : Reg R} (F : ι → BS X) (Q : BS Y) :
    Q.Free → M.put (fun i => Q ⊗ₛ F i) = Q ⊗ₛ M.put F
  fixed {X : Reg R} (Q : BS X) : Q.Free → M.put (fun _ => Q) = Q
  credit {X : Reg R} (F : ι → BS X) :
    (∀ i, (F i).s.InRange (-1) 1) → ∀ t, Credit X.b (t-1) ((M.put F).s.ge t)
  projects {A X : Reg R} (w : ∀ i, Wall (p i) A.b)
    (U : ∀ i, (w i).Block → BS X)
    (δ η : ℝ) : 0 ≤ η → η ≤ 1 → 0 ≤ δ →
    (∀ i, (1-δ) * A.b.rank ≤ (w i).mass) →
    (∀ i r, (U i r).s.InRange (-1) 1) →
    (∀ i r, (U i r).mean ≤ η) →
    ∃ Y : BS (A ⊗ᵣ X), Y.mean ≤ η + δ ∧ M.Projects Y w U

end Mixer

/-- Mixer availability. -/
def HasMixer (R : Arith) [Coherent R] [NeutralTensor R] :=
  ∀ {ι : Type} [Fintype ι] (p : ι → R.Place),
    (Pairwise fun i j => (p i).Coprime (p j)) → (∑ i, (p i).weight) = 1 →
      ∃ M : Mixer p, M.Good

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
