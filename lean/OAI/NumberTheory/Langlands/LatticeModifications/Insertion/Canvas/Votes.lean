module

public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Ledger
public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Canvas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Ballots from meter prices

Arithmetic interface for pricing via signature meters, Paper 4 unary
and contact insertion. Assume pricing the ballot: pay using `vote j`
as target color for each paid chunk j, adding

* a credit term,
* a wage (vertex bias, tangential valuation coordinate from an
available signature, and surcharge for this signature vs. the
vote target) from each paid chunk.

Compare to the bids due to prove `Ledger.Priced`. The earlier- than-target
signatures can have negative surcharges covered by hierarchical spacing;
no positive price floor or abort option is needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Canvas

variable {J C V I Node : Type*} (P : Canvas J C V I)

/-- A signature `F.idx n` may inform the price for target `i` if the
node is ready and of controlled valuations. -/
structure MayUse [LT I] (F : Forest I Node) (K : ℝ) (x : V → I → ℝ)
    (ready : Node → I → Prop) (i : I) (n : Node) : Prop where
  here : ready n (F.idx n)
  range : (¬ F.idx n < i) → ready n i
  small : ∃ w, ∀ v, x v (F.idx n) ≤ K * P.T w (F.idx n)
  last : F.idx n < i → F.dim n = 0 ∧ ∀ v, x v (F.idx n) = 0

/-- Price parameters. -/
structure Rate (V I : Type*) where
  /-- Credit already available (included in the markup). -/
  credit : ℝ
  advance : V → ℝ
  tax : V → I → I → ℝ

/-- Wage for voting a color, using signature `t`. -/
def wage (R : Rate V I) (b : V → ℝ) (x : V → I → ℝ) (c : C) (t : I) : ℝ :=
  let v := (P.label c).1
  let i := (P.label c).2
  P.σ * (R.advance v + b v + x v t + R.tax v i t)

variable [Fintype J] [LinearOrder J] [Fintype C] [LinearOrder C]

def coupon (R : Rate V I) (j : J) (c : C) : ℝ :=
  let v := (P.label c).1
  let i := (P.label c).2
  P.σ * (R.advance v + P.T v i) - P.δ * Shift.weight j c

def balance (R : Rate V I) (k : Knot J C P.d) : ℝ :=
  R.credit - ∑ j ∈ k.paid, P.coupon R j (k.vote j)

/-- Effective wage after coupon. -/
lemma wage_sub (R : Rate V I) (b : V → ℝ) (x : V → I → ℝ) (c : C) (t : I) (j : J) :
    P.wage R b x c t - P.coupon R j c =
    P.σ * (b (P.label c).1 + (x (P.label c).1 t +
      R.tax (P.label c).1 (P.label c).2 t - P.T (P.label c).1 (P.label c).2)) +
      P.δ * Shift.weight j c := by
  simp only [wage,coupon]; ring

variable [LinearOrder I]

structure Fits (R : Rate V I) : Prop where
  equal (v i) : R.tax v i i = 0
  early (v i) {t} : i < t → P.T v i ≤ R.tax v i t
  late (v i) {t} : t < i → P.T v i ≤ R.tax v i t + P.T v t / 2
  balance (k) : 0 ≤ P.balance R k

variable {P} {R : Rate V I}

lemma Fits.at_target (h : P.Fits R) (b : V → ℝ) (x : V → I → ℝ) (c : C) (j : J) :
    P.wage R b x c (P.label c).2 - P.coupon R j c = (P.grid b x).cost j c := by
  rw [wage_sub, h.equal, add_zero]
  rfl

variable [Nonempty C] [Fintype V]
variable {F : Forest I Node} {K : ℝ} {b : V → ℝ} {x : V → I → ℝ}
    {ready : Node → I → Prop}

lemma Fits.fair (h : P.Fits R) (hx : P.Test F K x ready)
    {c : C} {n : Node} (a : P.MayUse F K x ready (P.label c).2 n)
    (b : V → ℝ) (j : J) :
    (P.grid b x).bid j ≤ P.wage R b x c (F.idx n) - P.coupon R j c := by
  let v := (P.label c).1
  let i := (P.label c).2
  suffices F.idx n = i ∨ ∃ t, x v t = 0 ∧ P.T v i ≤ R.tax v i (F.idx n) + P.T v t / 2 by
    rcases this with e | ⟨t,ht,hfee⟩
    · rw [e, h.at_target]
      exact Grid.bid_le ..
    · rw [wage_sub]
      refine (hx.bid_low b v ht j).trans ?_
      refine le_trans ?_ (le_add_of_nonneg_right
        (mul_nonneg hx.small.step_nonneg (Nat.cast_nonneg _)))
      apply mul_le_mul_of_nonneg_left _ hx.small.sigma.le
      change b v - _ ≤ b v + (x v (F.idx n) + R.tax v i (F.idx n) - P.T v i)
      linarith only [hx.forest.values v (F.idx n), hfee]
  rcases lt_trichotomy (F.idx n) i with e|e|e
  · exact Or.inr ⟨_, (a.last e).2 v, h.late v i e⟩
  · exact Or.inl e
  · obtain ⟨t,ht⟩ := hx.forest.unit v
    exact Or.inr ⟨_, ht, (h.early v i e).trans
      (le_add_of_nonneg_right (half_pos (hx.forest.hier.pos ..)).le)⟩

/-- Total earnings for the ballot. `s i` is the available signature
used for colors of target signature `i`. Promised high earnings whenever
the signatures used are on target. -/
def Total (P : Canvas J C V I) (F : Forest I Node) (K : ℝ)
    (R : Rate V I) (k : Knot J C P.d)
    (b : V → ℝ) (x : V → I → ℝ) (ready : Node → I → Prop)
    (markup e low high : ℝ) : Prop :=
  ∀ s : I → Node, (∀ i, P.MayUse F K x ready i (s i)) →
    let t := fun j => F.idx (s (P.label (k.vote j)).2)
    let y := markup - R.credit + ∑ j ∈ k.paid, P.wage R b x (k.vote j) (t j)
    y - e ≤ low ∧
      ((∀ j ∈ k.paid, t j = (P.label (k.vote j)).2) → high ≤ y + e)

variable [Nonempty J] [Fintype I] [Nonempty I] [Nonempty V]

lemma Total.due {k : Knot J C P.d} {markup e low high : ℝ}
    (h : P.Total F K R k b x ready markup e low high)
    (fit : P.Fits R) (hx : P.Test F K x ready) (hit : P.Hit b x) :
    let due := markup + ∑ j ∈ k.paid, (P.grid b x).bid j
    due ≤ low + (P.balance R k + e) ∧
      (k.colors = (P.grid b x).close P.τ → high + (P.balance R k + e) ≤ due + 2 * e) := by
  have : ∀ i, ∃ n, P.MayUse F K x ready i n ∧
      (∀ j v, P.label.symm (v, i) ∈ (P.grid b x).close P.τ j → F.idx n = i) := by
    intro i
    obtain ⟨n,hr,hs,hb,hc,hl⟩ := hx.for_meter hit i
    exact ⟨n, ⟨hr,fun ne => hs (le_of_not_gt ne),hb,hl⟩, hc⟩
  choose s hs near using this
  obtain ⟨lo,hi⟩ := h s hs
  let t := fun j => F.idx (s (P.label (k.vote j)).2)
  let z := fun j => P.wage R b x (k.vote j) (t j)
  dsimp only [balance]
  constructor
  · have g : ∑ j ∈ k.paid, (P.grid b x).bid j ≤ ∑ j ∈ k.paid, (z j - P.coupon R j (k.vote j)) :=
      Finset.sum_le_sum fun j _ => fit.fair hx (hs _) b j
    rw [Finset.sum_sub_distrib] at g
    change markup - R.credit + ∑ j ∈ k.paid, z j - e ≤ _ at lo
    linarith only [lo,g]
  · intro hc
    have ht : ∀ j ∈ k.paid, t j = (P.label (k.vote j)).2 := by
      intro j hj
      refine near _ j (P.label (k.vote j)).1 ?_
      rw [Prod.mk.eta, Equiv.symm_apply_apply, ← hc]
      exact (k.chamber.nonempty j).choose_spec
    have g : ∑ j ∈ k.paid, (z j - P.coupon R j (k.vote j)) =
        ∑ j ∈ k.paid, (P.grid b x).bid j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      dsimp only [z]
      rw [ht j hj, fit.at_target, Knot.vote_wins hx.small.tau hc hj]
    rw [Finset.sum_sub_distrib] at g
    have u : high ≤ markup - R.credit + ∑ j ∈ k.paid, z j + e := hi ht
    linarith only [u,g]

/-- Ballot payments imply a ledger is priced.
Coordinate witnesses may depend on the ballot as well as the site. -/
lemma priced {X A B : Type*} [TopologicalSpace X]
    [Lattice A] [Ranked A] [Lowers A]
    [Lattice B] [Ranked B] [Lowers B]
    {Src : Surface X A} {Res : Surface X B} {e H δ : ℝ}
    {l : Ledger X J C P.d}
    (g : l.Good) (t : l.τ = P.τ) (fit : P.Fits R)
    (e₀ : 0 ≤ e) (e₁ : 2 * e ≤ δ^2 * l.κ)
    (ballot : ∀ k, ∃ low high, Pricing Src Res l.hall H low high ∧
      ∀ z ∈ l.hall, ∃ b x ready, P.Test F K x ready ∧ l.grid z = P.grid b x ∧
        P.Total F K R k b x ready (l.markup z) e (low z) (high z)) :
    l.Priced Src Res H δ := by
  intro k
  obtain ⟨low,high,price,h⟩ := ballot k
  have marg (z) (hz : z ∈ l.hall) :
      l.share k z ≤ low z + (P.balance R k + e) ∧
        (z ∈ l.region k → high z + (P.balance R k + e) ≤ l.share k z + δ^2 * l.κ) := by
    obtain ⟨b,x,r,hx,eq,bill⟩ := h _ hz
    have hit : P.Hit b x := by
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
      rw [Hit, ← eq, ← t, ← g.colors_eq hi]
      exact i.chamber
    obtain ⟨lo,hi⟩ := bill.due fit hx hit
    unfold Ledger.share
    rw [eq]
    refine ⟨lo, fun h => (hi ?_).trans (add_le_add le_rfl e₁)⟩
    rw [← eq, ← t, ← g.colors_eq h]
  exact ⟨_,_, price.shift (add_nonneg (fit.balance k) e₀), fun _ h => (marg _ h).1,
    fun _ h => (marg _ (l.region_hall _ h)).2 h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Canvas
