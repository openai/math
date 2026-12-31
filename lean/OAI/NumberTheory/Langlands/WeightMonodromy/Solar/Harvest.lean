module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Office

/-!
# The Harvest and Charge APIs

An array `y : ℝ → Ticket R A` has `Harvest O y v fee` when the
right terminal seam ray y at S, speed-square v, admits raw bills that
can be efficiently tested in the three calibration configurations and
act as arch-compatible boosters on the pay side.

A charge conclusion here is for a single `x`, also centered/rank zero,
admitting stamps at negligible loss. It will imply the full Signals budget
after shifting test and seed points.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Thread Bose Tensor MeasureTheory Filter

variable {R V : Type} [CommRing R] {A : Row Wires}

/-- Bill of x bounded by bill of y plus c in any background. -/
def Boost {K : Type} [Field K] {D : Type} [CommRing D] [Algebra K D]
    (p : Price Space K) (x y : Sheet Space D) (c : ℝ) : Prop :=
  ∀ s : Back Space K D, bill p s x ≤ bill p s y + c

def Port.sales (P : Port R) (t u : ℝ) (x : P.T.Raw A) (i : Index)
    (w : P.T.Sample i) (r : Sheet Space (A.Raw i.n → R)) :=
  income t u x i w (P.burn (P.T.tag i w) r)

structure Receipt (O : Office R V) (y : ℝ → Ticket R A) (v fee l U ε S t : ℝ) (i : Index)
    (act pay : Sheet Space (A.Raw i.n → R)) : Prop where
  stamp : Stamp (O.mass * i.b) (peak O.house) act pay 1
  post : Outpost i U S t act
  boost (w : O.star.T.Sample i) :
    Boost (O.star.T.p i w)
      (last (i.s * (S*t)) (((y S).play O.star).up i (O.star.T.tag i w)))
      (O.star.burn (O.star.T.tag i w) pay)
      (i.s/t * (S * v / 2 + fee / O.mass + ε))
  far (j : V) (w : (O j).T.Sample i) :
    (O j).sales t 0 ((y l).play _) i w act ≤ ↑(-l*v + ε)
  near (j : V) (w : (O j).T.Sample i) :
    (O j).sales t U ((y l).play _) i w act ≤ ↑((U+1)*v/2 + ε)
  origin (j : V) (w : (O j).T.Sample i) :
    (O j).sales (A := A) t (U+1) 0 i w act ≤ ↑((U+1)*v/2 + ε)

def Harvest (O : Office R V) (y : ℝ → Ticket R A) (v fee : ℝ) : Prop :=
  ∀ (l U ε : ℝ), 0 < l → l < U → 0 < ε →
    ∀ᶠ S in atTop, ∀ᶠ t in atTop, ∀ᶠ i in omega.f,
      ∃ act pay, Receipt O y v fee l U ε S t i act pay

/-- Can stamp as small as desired (target depending on the row index n)
by shifting the pay score by an arbitrarily small negative constant. -/
def Pass (O : Office R V) {I : ℕ → Type} [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]
    (f : ∀ i : Index, Sheet Space (I i.n → R)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ c : ℕ → ℝ, (∀ n, 0 < c n) →
    ∀ᶠ i in omega.f, Stamp (O.mass * i.b) (peak O.house) (f i) ((f i).shift (-ε)) (c i.n)

structure Sound (O : Office R V) (x : Ticket R A) : Prop where
  good (j) : (x.play (O j)).Good
  rank (j) : rk (x.pt (O j)) = 0

def strike (O : Office R V) (x : Ticket R A) (y : ℝ → Ticket R A) (v : ℝ) (j : V)
    (l : ℝ) : ℝ :=
  dist (x.pt (O j)) ((y l).pt (O j)) ^ 2 / (2*l) - l*v/2

open scoped Topology

class ChargeAPI : Prop where
  charge {R V : Type} [CommRing R] {A : Row Wires} {O : Office R V}
    {x : Ticket R A} {y : ℝ → Ticket R A} {v fee : ℝ} {b : V → ℝ}
    (hv : 0 ≤ v) (hx : Sound O x) (hy : ∀ l : ℝ, 0 < l → Sound O (y l))
    (test : Pass O x.dn) (harvest : Harvest O y v fee)
    (follows : ∀ j, Tendsto (strike O x y v j) atTop (𝓝 (b j))) :
    ∑ j ∈ O.marked, O.wt j * (b O.base - b j) ≤ fee

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
