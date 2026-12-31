module

public import OAI.NumberTheory.Langlands.Colors

/-!
# Wire seeds of approximations and joint challenges

We will reduce the mixed target to a single pair of individual wires
extended by one neutral spectator on the right, i.e. a finite word.
No universal support for all lift terms at once is necessary.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Axes

open FundamentalCurve Pairing Forms Shadow CategoryTheory Filter Topology Jet
open scoped Ac

variable {k : Type} [Field k] [Points k] {K : Kit k} {n : ℕ}
  {X : Axes K n}

/-- Seed for approximation in one leg. Fixed on a single word. -/
structure Seed (X : Axes K n) (d : ℕ) where
  R : CommAlgCat.{0} k
  ρ : R →ₐ[k] K.R
  pt : Bool → Fin d → Phi R
  w : X.P.Word
  op : R → Mor w.obj w.obj

namespace Seed

open Analysis.Langlands

variable {d : ℕ}

/-- Certifying a seed for given target data on a leg. -/
structure Fits (U : X.Seed d) (m : Metering K) (i : Fin n)
    (z : Bool → Fin d → K.H) (δ : ℝ) : Prop where
  rat x : K.s.rat (U.ρ x)
  place x : X.axis i (U.ρ x) = X.F.put U.w (U.op x)
  remainder (s r) : m.remainder U.ρ (U.pt s r) (z s r) ≤ δ

variable (U V : X.Seed d)

variable {S : CommAlgCat.{0} k}

def point (f : U.R ⟶ S) (g : V.R ⟶ S) (s : Bool) (r : Fin d) : Phi S :=
  Phi.map f (U.pt s r) + Phi.map g (V.pt s r)

def token (f : U.R ⟶ S) (g : V.R ⟶ S) : Square ℚ (Phi S) :=
  cash fun s r => 2 • Square.sq ℚ (U.point V f g s r)

/-- An action and a lift on a joint wire with a spectator. -/
structure Jam where
  S : CommAlgCat.{0} k
  good : Trop.ManyUnits k S
  f : U.R ⟶ S
  g : V.R ⟶ S
  spec : X.P.Word
  size : X.W.size spec.obj = 1
  sep : Disjoint V.w.rows spec.rows
  sep' : Disjoint U.w.rows (V.w.pair spec sep).rows
  act : S →ₐ[k] X.d.R
  op (x : S) : Mor (U.w.obj ⊗ₒ (V.w.obj ⊗ₒ spec.obj)) (U.w.obj ⊗ₒ (V.w.obj ⊗ₒ spec.obj))
  put x : X.F.put (U.w.pair _ sep') (op x) = act x
  left x : op (f x) = U.op x ▷ₐ (V.w.obj ⊗ₒ spec.obj)
  right x : op (g x) = U.w.obj ◁ₐ (V.op x ▷ₐ spec.obj)
  rat x : X.s.rat (act x)
  D : Trop k S
  lift : Phi.SquareLift (U.token V f g) D

namespace Jam

variable {U V} (j : Jam U V)

abbrev word := U.w.pair _ j.sep'

abbrev price (C : X.Colors) (i : Fin n) : Trop.Price k j.S :=
  (Reading.fixed j.act).price (C.meter i)

def cost (C : X.Colors) (i i' : Fin n) : ℝ :=
  j.price C i |j.D| + j.price C i' |j.D|

end Jam
end Seed

namespace Trial

variable (t : Trial K n)

def Covered (C : X.Colors) (m : Metering K) (δ ε : ℝ) : Prop :=
  ∃ U V : X.Seed t.d,
    U.Fits m t.i (fun s r => t.z s r t.i) δ ∧
    V.Fits m t.j (fun s r => t.z s r t.j) δ ∧
    Disjoint U.w.rows V.w.rows ∧
    ∀ j : Seed.Jam U V, t.goal ≤ (t.B : ℝ)^2 * j.cost C t.i t.j + ε

end Trial

/-- Finite-wire target. -/
def Colors.Seeds (C : X.Colors) (m : Metering K) : Prop :=
  ∀ (t : Trial K n) {δ ε}, 0 < δ → 0 < ε → t.Covered C m δ ε

end OAI.NumberTheory.Langlands.HeckeLFunctions.Axes
