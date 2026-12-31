module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
public import OAI.NumberTheory.Langlands.AG.KoszE

/-!
# Exponential matching

Over a carrier, express a class in weak K with support as a rational
combination of intervals (or, as applicable, lines). Read the corresponding
degree of each exponential difference as a polynomial in the symbols for
measured directions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint
open _root_.CategoryTheory AG Space Counter Lab

def expPart {ι : Type} [Finite ι] (j : ℕ) (x : ι → ℝ) : MvPolynomial ι ℂ :=
  (j.factorial : ℚ)⁻¹ • Euler.dir (rc x) ^ j

namespace Node
variable {k : Type} [Field k] (X : Node k)

abbrev K := WK X.cap X.gd.steps

def Map.kPull {X Y : Node k} (u : X.Map Y) : Y.K →ₗ[ℚ] X.K :=
  WK.pullG u.map u.sub

inductive Match {ι : Type} [Finite ι] (H : (ι → ℝ) →ₗ[ℝ] EPicR X.gd)
    (j : ℕ) : X.K → MvPolynomial ι ℂ → Prop
  | line (L : ELine X.gd) (h : Set.univ ⊆ X.cap)
      {x} (hx : EPicR.cls L = H x) :
      Match H j (WK.enlarge h (WK.LE L)) (expPart j x)
  | slice (L : ELine X.gd) (s : EStamp X.gd) (h : s.supp ⊆ X.cap)
      {x y} (hx : EPicR.cls L = H x) (hy : EPicR.cls s.L = H y) :
      Match H j (WK.mul Set.inter_subset_right (WK.LE L) (WK.koszE s h))
        (expPart j x - expPart j (x + y))
  | zero : Match H j 0 0
  | add {x y A B} : Match H j x A → Match H j y B → Match H j (x+y) (A+B)
  | smul {x A} : Match H j x A → ∀ q : ℚ, Match H j (q • x) (q • A)

def MatchOn {ι : Type} [Finite ι] (H : (ι → ℝ) →ₗ[ℝ] EPicR X.gd)
    (j : ℕ) (t : Set X.space.Pt) (x : X.K) (A : MvPolynomial ι ℂ) :=
  ∀ ⦃Y⦄ (u : Map Y X), Reduced Y.space → (∀ y, ptMap u.f y ∈ t) →
    Y.Match ((EPicR.pull u.map).comp H) j (u.kPull x) A

end Node

namespace Window
variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ] {P : Counter S σ}
  {X : Node R.k}

/-- On each indicated carrier the underlying K class matches the
formula in the script. -/
def Matches (w : Window X P) (s : P.desk.Script) (j : ℕ) (x : X.K) :=
  ∀ ⦃d A⦄, (d,A) ∈ s →
    w.view.MatchOn P.H j (P.M.supp (P.costs.eCost d)) (w.gaze.kPull x) A

end Window
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint
