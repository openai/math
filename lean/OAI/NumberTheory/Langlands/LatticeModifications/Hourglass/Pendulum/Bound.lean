module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Normalized Annual cost comparison: numeric lemma API. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pendulum

/-- A row's two inequalities: source cost `x`, target cost `y`;
start ranks `a,b`; start/end vertical loss bounds `la,lb`. -/
def Tracks (x y a b la lb : ℝ) :=
  x ≤ y + lb ∧ y ≤ x + la + b - a

section Data

/-- Weight and volume profile on terms of input matrix. -/
structure Loads (cap : ℝ) (ι : Type) where
  wt : ι → ℝ
  vol : ι → ℝ
  okay : ∀ i, 0 ≤ wt i
  bound : ∀ i, vol i ≤ cap

variable {cap : ℝ} {ι : Type} [Fintype ι]

def Loads.total (P : Loads cap ι) := ∑ i, P.wt i

def Loaded (P : Loads cap ι) (ε r a : ℝ) :=
  ∃ v : ι → ℝ, (∀ i, |v i / r - P.vol i| ≤ ε) ∧ a = ∑ i, P.wt i * v i

structure Fare (P : Loads cap ι) (ε r : ℝ) where
  size : ℝ
  cost : ℝ
  pos : 0 ≤ cost
  le : cost ≤ size
  size_loaded : Loaded P ε r size

variable {ε : ℝ} {P : Loads cap ι} {n : ℕ}


def PathCase (endWt : ℝ) (t : Fin n → ℝ) (L : ∀ j, Fare P ε (t j))
    {r : ℝ} (x : Fare P ε r) : Prop :=
  0 < r ∧
  (∑ j, t j) ≤ ε*r ∧
  ∃ w : Fare P ε r,
    Tracks x.cost w.cost x.size w.size (P.total*(ε*r)) (endWt*(ε*r)) ∧
    Tracks (∑ j, (⌊r / (n*t j)⌋₊ : ℝ) * (L j).cost) w.cost
      (∑ j, (⌊r / (n*t j)⌋₊ : ℝ) * (L j).size) w.size (P.total*(ε*r)) (endWt*(ε*r))

end Data

class BoundLaw : Prop where
  bill {cap : ℝ} (hc : 1 ≤ cap) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    {ι : Type} [Fintype ι] {P : Loads cap ι}
    {a r p : ℝ} (ra : Loaded P ε r a) (hr : 0 < r) (hp : 0 ≤ p)
    (pin : |p*r-1| ≤ ε) :
    p*a ≤ 2*(cap+1)*P.total
  bound {cap : ℝ} (hc : 1 ≤ cap) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    {ι : Type} [Fintype ι] {P : Loads cap ι}
    {endWt : ℝ} (hend : 0 ≤ endWt)
    {n : ℕ} (hn : 0 < n) (t : Fin n → ℝ) (ht : ∀ j, 0 < t j)
    (L : ∀ j, Fare P ε (t j))
    {r s p q : ℝ} (x : Fare P ε r) (y : Fare P ε s)
    (hx : PathCase endWt t L x) (hy : PathCase endWt t L y)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (pr : |p*r-1| ≤ ε) (qs : |q*s-1| ≤ ε) :
    |p*x.cost - q*y.cost| ≤ 100*ε*(cap+1)*(P.total+endWt)

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pendulum
