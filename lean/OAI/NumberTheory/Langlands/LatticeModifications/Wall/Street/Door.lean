module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.White
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Point
public import OAI.NumberTheory.Langlands.LatticeModifications.JetLift

/-!
# Reading gauge ambiguities
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}

abbrev Door (R : Roster) (k : ℕ∞) := jet R.p R.k R.n R.E k

variable {D : Setting R} {O : Layer S} {k : ℕ∞} {X Y : Space R.k}

/-- Selected residue gauge to finite precision. On every basic return,
the chosen sheet must come from the *set* plaque, with closing matrix
taking its prescribed correction. We ask this equation at rational
points, not on the whole source; our sources will all be charted and
our targets separated. -/
def Echo (i : R.I) (r : Reading D O) (aim : D.Stone → R.JAll)
    (p : X ⟶ O.sp) (g : X ⟶ Door R k) : Prop :=
  ∀ (x : X R.home) (b : Badge S R.home) (d : D.Stone),
    b.White → r.pick b.inspector d = p.app x →
    ∃ w : Gauge R.n R.E (WittVector R.p R.home),
      Gauge.laurent w = (aim d • b).g i ∧ Gauge.trunc k w = g.app x

/-- Every rational point gives a (residual) basic return. -/
def Lit (r : Reading D O) (p : X ⟶ O.sp) : Prop :=
  ∀ (x : X R.home), ∃ (b : Badge S R.home) (d : D.Stone),
    b.White ∧ r.pick b.inspector d = p.app x

variable {i : R.I} {r : Reading D O} {aim : D.Stone → R.JAll}
  {p : X ⟶ O.sp} {g : X ⟶ Door R k}

lemma Echo.pull (h : Echo i r aim p g) (f : Y ⟶ X) :
    Echo i r aim (f ≫ p) (f ≫ g) := fun y => h (f.app y)

lemma Lit.pull (h : Lit r p) (f : Y ⟶ X) :
    Lit r (f ≫ p) := fun y => h (f.app y)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
