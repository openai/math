module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Defs

/-!
# Hodge grid language

*Arithmetic estimates* §G–H and *p-adic Schanuel*. Based on these manuscripts;
`PairGauge` lets us parameterize the X,H,Y quantities so as not to depend
on energy syntax here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Metric Filter Topology OAI.NumberTheory.Transcendence.Schanuel.CAT OAI.NumberTheory.Transcendence.Schanuel.MovingFlags LimitStates
open scoped Alphabet

variable [Digit]

variable {α : Type} {B : Batch α} {t : Therm}

/-- Elliptic energy o(log K / K). -/
def PairGauge.LowCost (P : PairGauge) (K : LogScale B.U) (x y : ComplexBandFamily B t Unit) : Prop :=
  Tendsto (fun i => (K.height i / Real.log (K.height i)) * P.H (x i) (y i))
    B.U (𝓝 0)

namespace BandFamily

def Interpolation (positive : Bool) (x y : ComplexBandFamily B t Unit) : Prop :=
  ∀ R > 0, ∀ ε > 0, ∀ᶠ i in B.U, StateSpace.Interpolates positive (x i) (y i) R ε (B.weight i)

def Localizes {I : Type} [Finite I] (x : BandFamily B t I) (b : Bond) (K : LogScale B.U) : Prop :=
  ∀ᶠ i in B.U, (x i).Close b (K.height i)

def Speed {I : Type} [Fintype I] [DecidableEq I] (x : ComplexBandFamily B t I)
    (K : LogScale B.U) (c : ℝ) : Prop :=
  ∀ᶠ i in B.U, OrbitBound (x i) (Real.exp (c * K.height i))

def asPair (x y : ComplexBandFamily B t Unit) : ComplexBandFamily B t Bool :=
  fun i => pair (x i) (y i)

lemma asPair_eq (x y : ComplexBandFamily B t Unit) :
    asPair x y = BandFamily.cfamily (pick x y) := by
  funext i
  unfold asPair pair cfamily
  apply congrArg
  funext j
  cases j <;> rfl

end BandFamily

/-- An array. Entries outside the index range are immaterial. -/
structure Square (B : Batch α) (t : Therm) where
  raw : ℤ × ℤ → ComplexBandFamily B t Unit

def Grid.In (N : ℕ) (i : ℤ × ℤ) : Prop :=
  (- (N : ℤ) ≤ i.1 ∧ i.1 ≤ N) ∧ (- (N : ℤ) ≤ i.2 ∧ i.2 ≤ N)

variable [Arena.Facts]

namespace FullBand

def Signed (positive : Bool) (a b : ComplexBand B t Unit) : Prop :=
  BandFamily.Interpolation positive a.rep b.rep

variable {I : Type} [Finite I]

structure Saturated (a b : FullBand B t I) : Prop where
  le : a ≤ b
  finite : a.Local b
  sq : a.sq b = algebraMap ℝ _ t.width * (b.length - a.length)

/-- Retains the length difference after restriction. -/
def Resolved (a b : FullBand B t I) (J : α → Region) : Prop :=
  (b.onBand J).length - (a.onBand J).length = b.length - a.length

/-- Purity and length profile of restrictions on macroscopic bands:
step at θ. -/
def Profile (a : FullBand B t I) (θ : ℝ) : Prop :=
  ∀ ⦃J : α → Region⦄ ⦃l u⦄, B.Box J l u →
    (a.onBand J).PureOn t.l t.u ∧
    (a.onBand J).length - (Obj.anchor B (fun i => Labels ((J i).all I)) t.l).length =
      algebraMap ℝ _ (Nat.card I * t.width * (u - max l (min u θ)))

end FullBand

def Square.node (W : Square B t) (i : ℤ × ℤ) : ComplexBand B t Unit := (W.raw i).obj

namespace Grid

structure Step (positive : Bool) (a b : ComplexBand B t Unit) : Prop where
  le : a ≤ b
  length : b.length - a.length = algebraMap ℝ _ t.width
  sq : a.sq b = algebraMap ℝ _ (t.width ^ 2)
  signed : a.Signed positive b

/-- Antidiagonal step. -/
def Diag (N : ℕ) (i j : ℤ × ℤ) : Prop :=
  In N i ∧ In N j ∧ j = i + (1,-1)

/-- The content of Theorem G.9 other than the mark. Parameterized also by
the speed exponents so they can be uniform in thermal data. -/
structure Core (P : PairGauge) (K : LogScale B.U) (N : ℕ) (speed : ℕ → ℝ)
    (W : Square B t) : Prop where
  width : 0 < t.width
  size : 1 ≤ N
  good ⦃i⦄ : In N i → (W.raw i).Good

  uniform : ∃ b, ∀ i, In N i → (W.raw i).Localizes b K
  rate {I : Type} [Fintype I] [DecidableEq I] (f : I → ℤ × ℤ) (hf : ∀ i, In N (f i)) :
    (BandFamily.cfamily fun i => W.raw (f i)).Speed K (speed (Nat.card I))
  energy ⦃i j⦄ : Diag N i j → P.LowCost K (W.raw i) (W.raw j)
  meet ⦃i j⦄ : In N i → In N j → W.node i ⊓ W.node j = W.node (i ⊓ j)
  join ⦃i j⦄ : In N i → In N j → W.node i ⊔ W.node j = W.node (i ⊔ j)
  right ⦃i j⦄ : In N i → In N j → j = i + (1,0) → Step true (W.node i) (W.node j)
  up ⦃i j⦄ : In N i → In N j → j = i + (0,1) → Step false (W.node i) (W.node j)
  pure ⦃i⦄ : In N i → (W.node i).Pure
  conj ⦃i⦄ : In N i → (W.node i).conj = W.node i.swap

/-- The specification of four distinguished nodes in Theorem G.9. -/
structure Mark (W : Square B t) (marker red plus minus : ComplexBand B t Unit) : Prop where
  marker_eq : W.node (0,0) = marker
  red_eq : W.node (1,1) = red
  plus_eq : W.node (1,0) = plus
  minus_eq : W.node (0,1) = minus

def radius (N : ℕ) : ℝ := 2 + 12 * N

/-- Including finite resolution (Corollary G.11) and an API convenience
(transport across two edges by the sweep estimate). -/
structure Built (P : PairGauge) (K : LogScale B.U) (N : ℕ) (speed : ℕ → ℝ)
    (W : Square B t) : Prop extends Core P K N speed W where
  zero ⦃i⦄ : In N i → i.1 + i.2 = 0 → (W.node i).Profile 0
  two ⦃i⦄ : In N i → i.1 + i.2 = 2 → (W.node i).Profile (-1)
  resolved ⦃J l u⦄ : B.Box J l u → l ≤ - radius N → radius N ≤ u →
    (W.node (-(N:ℤ),-(N:ℤ))).Resolved (W.node (N,N)) J
  transport ⦃i j i' j'⦄ (h : Diag N i i') (h' : Diag N j j')
    (z : α → ℝ) (hz : ∃ C, ∀ᶠ k in B.U, |z k| ≤ C * K.height k) :
    ((W.node i).dial z).D (W.node j) = ((W.node i').dial z).D (W.node j')

/-- With representatives also displaying the low-cost bottom row,
cf. *p-adic Schanuel* §9.5. -/
structure HodgeGridData (P : PairGauge) (K : LogScale B.U) (N : ℕ) (speed : ℕ → ℝ)
    (W : Square B t) : Prop extends Built P K N speed W where
  row (j : ℤ) : -(N:ℤ) < j → j ≤ N → ∃ C, ∀ᶠ i in B.U,
    P.X (W.raw (j-1,-(N:ℤ)) i) (W.raw (j,-(N:ℤ)) i) ≤ C

/-- Rank-two transport, Lemma G.10. -/
def RankTwo (B : Batch α) (P : PairGauge) (K : LogScale B.U) : Prop :=
  ∀ ⦃t⦄ ⦃x y : ComplexBandFamily B t Unit⦄, x.Good → y.Good →
  (∃ c, (x.asPair y).Speed K c) →
  P.LowCost K x y →
  ∀ J : α → Region, B.Narrow (fun i => Word (J i)) →
  ∀ s, s = t.l ∨ s = t.u →
    (x.obj.onBand J = Obj.anchor _ _ s ↔ y.obj.onBand J = Obj.anchor _ _ s)

/-- A cheap edge for the sweep estimate, with mere orbit Lipschitzness. -/
structure Cheap (P : PairGauge) (K : LogScale B.U) (x y : ComplexBandFamily B t Unit) : Prop where
  left : x.Good
  right : y.Good
  loc_left : ∃ b, x.Localizes b K
  loc_right : ∃ b, y.Localizes b K
  orbit : ∀ᶠ i in B.U, ∃ c, OrbitBound (pair (x i) (y i)) c
  cost : P.LowCost K x y
  dist : Tendsto (fun i => dist (x i) (y i) / Real.log (K.height i)) B.U (𝓝 0)

/-- What we need from Corollary G3. -/
def Conserves (B : Batch α) (P : PairGauge) (K : LogScale B.U) : Prop :=
  ∀ ⦃t : Therm⦄, 0 < t.width → ∀ ⦃x y x' y' : ComplexBandFamily B t Unit⦄,
  Cheap P K x y → Cheap P K x' y' →
  ∀ z : α → ℝ, (∃ C, ∀ᶠ i in B.U, |z i| ≤ C * K.height i) →
    (x.obj.dial z).D x'.obj = (y.obj.dial z).D y'.obj

/-- What we need from G6. -/
structure Path (P : PairGauge) (K : LogScale B.U) (minus plus : ComplexBand B t Unit)
    (b : Bond) (c : ℝ) (x : ℤ → ComplexBandFamily B t Unit) : Prop where
  close (j i) : (x j i).Close b (K.height i)
  maxwell (j i) : (x j i).Maxwell
  shear (j j' i) : ShearBound (x j i) (x j' i) (Real.exp (c * K.height i))
  cost (j) : P.LowCost K (x j) (x (j+1))
  zero : (x 0).obj = minus
  one : (x 1).obj = plus
  D (j) : (x j).obj.D (x (j+1)).obj = algebraMap ℝ _ t.width
  D' (j) : (x (j+1)).obj.D (x j).obj = algebraMap ℝ _ t.width
  sq (j) : (x j).obj.sq (x (j+1)).obj = algebraMap ℝ _ (2 * t.width ^ 2)
  conj (j) : (x j).obj.conj = (x (1-j)).obj

/-- What is needed from the complementary activation theorem and marker API. -/
structure Center (marker red plus minus : ComplexBand B t Unit) : Prop where
  meet : plus ⊓ minus = marker
  join : plus ⊔ minus = red
  pure : marker.Pure
  profile : marker.Profile 0
  band : ∃ J, B.Box J (-1) 0 ∧ marker.Resolved red J

/-- Stronger uniform bounds for some grids. -/
structure All (K : LogScale B.U) (N : ℕ) (speed : ℕ → ℝ) (b : Bond)
    (W : Square B t) : Prop where
  close (p i) : In N p → (W.raw p i).Close b (K.height i)
  maxwell (p i) : In N p → (W.raw p i).Maxwell
  rate {I : Type} [Fintype I] [DecidableEq I] (f : I → ℤ × ℤ) (i) :
    (∀ j, In N (f j)) →
    OrbitBound (StateSpace.cfamily fun j => W.raw (f j) i)
      (Real.exp (speed (Nat.card I) * K.height i))

end Grid

end OAI.NumberTheory.Transcendence.PeriodBounds
