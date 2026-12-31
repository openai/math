module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Tray

/-! # Crust problem: thinning and pricing a vertical stamp -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City

open _root_.CategoryTheory AG Space Node Rive Counter Battalion

universe u
variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  {C : City.{u} S σ T} {i j : C.Site}

variable [Finite σ] [Ovens C]

/-- Prices vertical in every charge degree. -/
def Sugar (i : C.Site) (x : i.view.K) :=
  ∀ n : ℕ, ∃ P ∈ i.Q.desk.vertical, i.view.Match i.Q.H n x P

def Candy (l : Ink i.total) (t : EStamp i.total.gd) :=
  ∀ h : l.Reaches t, Sugar i (i.spec.kPull (l.push h))

variable [ChartedAPI R.k]

/-- Specialization of the pushed ink can be priced globally by vertical
derivatives, after clearing denominators and thinning. In `Serve` we
select an output exponent where the ink indeed reaches. -/
def Crunch (l : Ink i.total) (d : EStamp i.total.gd) :=
  ∃ m : ℕ, 0 < m ∧ ∀ᶠ r in Filter.atTop, Candy l (i.pan.yard.drop R.p (d.pow m) r)

def Crust (C : City.{u} S σ T) [C.Flourishes] [Ovens C] :=
  ∀ ⦃i : C.Site⦄ (l : Ink i.total) (d : EStamp i.total.gd),
    d.supp ⊆ l.lining.supp → d.supp ⊆ i.shore →
      ∃ j, ∃ f : C.Road i j, Crunch (l.pull f.oven) (d.pull f.oven.map)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
