module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Arc
public import OAI.NumberTheory.Langlands.WireSys.Sub
public import Mathlib.Data.Nat.Prime.Defs

/-!
# Bookkeeping for families of window packets

A `Ledger` packages the common data of multiple window arcs on the
same tape. A `Page` is the jets belonging to a single request/profile,
for all widths where they ought to fit. This lets us reason separately
about:

* propagation of the laws for each individual page; and
* compatibility laws across requests, which come later.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open Filter
open scoped Ac Topology

variable {C : Ac.{0}} [Tensor C]

structure Ledger (S : WireSys C) where
  T : NNReal → C
  rad (p : Nat.Primes) (w u : NNReal) : Mor (T w) (T u)
  uses : Set Nat.Primes
  mult : ℝ
  sections (w : NNReal) {X} : S.pred X → S.pred (X ⊗ₒ T w)
  H : S.Sub
  lower {X} : S.pred X → ℝ → Prop

namespace Ledger
variable {S : WireSys C} (E : Ledger S)

structure OK : Prop where
  pos : 0 < E.mult
  mass (w) : S.mass (E.T w) = E.mult * w
  mono (w) {X} : Monotone (E.sections w (X := X))
  sections_mem (w) {X} (x : S.pred X) : E.H.mem (E.sections w x)
  clear (w) {X} {x : S.pred X} : E.H.mem x →
    E.sections w x = S.ten.cyl (E.T w) x
  zero {X} {x : S.pred X} : E.H.mem x → E.lower x 0
  dense {X} (x : S.pred X) :
    ∃ y : ℕ → S.pred X, Tendsto y atTop (𝓝 x) ∧ ∀ n, ∃ k, E.lower (y n) k

def BoundedBelowApprox {X} (x : S.pred X) : Prop :=
  ∀ ε > (0 : ℝ), ∃ y ≤ x, dist y x < ε ∧ ∃ k, E.lower y k

structure Page where
  K (w : NNReal) : S.pred (E.T w)
  jet (w : NNReal) {X} : S.pred X → S.pred (X ⊗ₒ E.T w)

namespace Page
variable {E} (a : E.Page)

def den (w) (X) := S.ten.lcyl X (a.K w)

/-- The generation formula, generically (`σ = id`) or under specialization. -/
def Renders (d : ℝ) {P : RawPP C} (σ : ∀ {X}, S.pred X → P.pred X) : Prop :=
  ∀ ⦃w : NNReal⦄, d ≤ w → ∀ {X} {x : S.pred X} {k}, E.lower x k → d ≤ w + k →
    σ (a.jet w x) = σ (E.sections w x) ⊔ σ (a.den w X)

/-- The transport formula. -/
def Travels (d : ℝ) {P : RawPP C} (σ : ∀ {X}, S.pred X → P.pred X) (p : Nat.Primes) : Prop :=
  ∀ ⦃w u : NNReal⦄, d ≤ w → w ≤ u → ∀ {X} (x : S.pred X),
    P.pre (X ◁ₐ E.rad p w u) (σ (a.jet u x)) = σ (a.jet w x)

def Clear (d : ℝ) : Prop :=
  ∀ ⦃w : NNReal⦄, d ≤ w → E.H.mem (a.K w) ∧ ∀ {X} (x : S.pred X), E.H.mem (a.jet w x)

structure Holds (d : ℝ) : Prop extends E.OK where
  nonneg : 0 ≤ d
  rk_K {w : NNReal} (hw : d ≤ w) : rk (a.K w) = E.mult * (w - d)
  bot {w : NNReal} (hw : d ≤ w) (X) : a.jet w (⊥ : S.pred X) = a.den w X
  rank {w : NNReal} (hw : d ≤ w) {X} (x : S.pred X) :
    rk (a.jet w x) = E.mult * d * rk x + rk (a.den w X)
  inc {w : NNReal} (hw : d ≤ w) {X Y} (f : Mor X Y) {x y} :
    S.map f x ≤ y → S.map (f ▷ₐ E.T w) (a.jet w x) ≤ a.jet w y
  lcyl {w : NNReal} (hw : d ≤ w) (Y) {X} (x : S.pred X) :
    S.map (tAssoc Y X (E.T w)).hom (a.jet w (S.ten.lcyl Y x)) =
      S.ten.lcyl Y (a.jet w x)
  carry {w u : NNReal} (hw : d ≤ w) (h : w ≤ u)
      {p} (hp : p ∈ E.uses) {X} (x : S.pred X) :
    S.map (X ◁ₐ E.rad p w u) (a.jet w x) ≤ a.jet u x
  sections_le {w : NNReal} (hw : d ≤ w) {X} (x : S.pred X) :
    E.sections w x ≤ a.jet w x
  generated : a.Renders d id

end Page
end Ledger
end OAI.NumberTheory.Langlands.FundamentalCurve
