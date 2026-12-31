module

public import OAI.NumberTheory.Langlands.LatticeModifications.Walk.Transfer
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Pointer and selection interfaces

The finite skeleton optimization. The main estimates for this
approach are split into three black boxes:

* `PointerBound` — variance through multiple scales by displacement after
  slit heat;
* `Bridge.transfer` — transfer of energy to slope heat;
* `Select` — stationary selection from a linear energy lower bound.

Here are the statements of the first and third, with definitions needed
to use them.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Walk

open Combinatorics.Langlands
open Node Heat Filter

/-- The outer parameter n (experiment indexed by p, fixed m). -/
def spanN (m p : ℕ) : ℕ := (m+2) * m^4 * 2^p

/-- Radius of slit stop at block index b (< m^4 * 2^p). -/
def radius (m b : ℕ) : ℕ := 2 ^ ((m+2)*b + 1)

/-- End of block and superblock width (2h times 2^m). -/
def blockEnd (m b : ℕ) : ℕ := (2 * radius m b) * 2 ^ m

/-- Neither side reached. -/
def Inside (h : ℕ) (w : Node) : Prop := w.nl < h ∧ w.nr < h

/-- At the first hit, on the - side. -/
def Fail (h : ℕ) (w : Node) : Prop := w.pos = -(h : ℤ) ∧ w.nl ≤ h ∧ w.nr < h

/-- At the first hit, on the + side. -/
def Win (h : ℕ) (w : Node) : Prop := w.pos = h ∧ w.nr ≤ h ∧ w.nl < h

section
variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- The state obtained after successful slit heat. -/
def restored (S : L ≃o L) (F : State L) (U : L) (w : Node)
    (h : (ord S).run w U = ⊤) : State L where
  toFun i := (ord S).run w (F i ⊓ U)
  mono' := fun _ _ he => (ord S).run_mono w (inf_le_inf (F.mono he) le_rfl)
  eventually_bot' := F.eventually_bot.mono fun _ hi => by rw [hi, bot_inf_eq, run_bot]
  eventually_top' := F.eventually_top.mono fun _ hi => by rw [hi, top_inf_eq, h]

/-- Geometric demand on a restored flag J: distance to any evolved flag G
plus t times boundary of G is large. Obtained via sign displacement. -/
def Displaced (S : L ≃o L) (ρ : RankFn L) (F J : State L) (t : ℕ) (B : ℝ) : Prop :=
  ∀ u : Node, let G := (ord S).states.run u F
    B * ρ ⊤ ≤ J.d1 G ρ + t * G.tr (boundary S ρ)

/-- One scale's input. U cuts out a half; a is the level shift loss for
capturing half the rank there. -/
structure SlitAt (S : L ≃o L) (ρ : RankFn L) (F : State L)
    (h t : ℕ) (U : L) (a : ℤ) : Prop where
  half : 2 * ρ U = ρ ⊤
  shift (i : ℤ) : ρ (F i) ≤ 2 * ρ (F (i+a) ⊓ U)
  fail (w) : Fail h w → (ord S).run w U = ⊥
  win (w) : Win h w → (ord S).run w U = ⊤
  displaced (w) (hw : Win h w) :
    Displaced S ρ F (restored S F U w (win w hw)) t ((a : ℝ) + 100)

/-- Pointer tree input. Use heap indices [1,2*2^p), tree edge cost c.
The scale demands are only on leaves. The m^4 repetitions per leaf let
us avoid needing sharp displacement precision. -/
structure PointerData (m p : ℕ) (c : ℤ) (S : L ≃o L) (ρ : RankFn L)
    (F : ℕ → State L) : Prop where
  cost : 0 ≤ c
  large : 1000 * (c+1) ≤ (m : ℤ)
  bot : ρ ⊥ = 0
  pos : 0 < ρ ⊤
  pres (x) : ρ (S x) = ρ x
  edge (i) : 2 ≤ i → i < 2 * 2^p →
    F i ≤ (F (i/2)).shift c ∧ F (i/2) ≤ (F i).shift c
  slit (l) : l < 2^p → ∀ j < m^4,
    ∃ U a, SlitAt S ρ (F (2^p+l))
      (radius m (l*m^4+j)) (blockEnd m (l*m^4+j)) U a
end

/-- Pointer variance bound: the generic heat of the root pointer
has energy linear in n (m fixed). -/
def PointerBound : Prop :=
  ∀ {L : Type*} [Lattice L] [BoundedOrder L] {m p : ℕ} {c : ℤ}
    {S : L ≃o L} {ρ : RankFn L} {F : ℕ → State L},
    PointerData m p c S ρ F →
    8 * (2:ℝ)^p ≤ energy (2 ^ spanN m p) (activity (ord S) ρ (boundary S ρ) (F 1))

/-- Slab observable, bounded through depth N, convex along each slab
including exits. Slab indices run 0 through depth; current index is a. -/
structure Test (N : ℕ) (g : Node → ℕ → ℝ) (K : ℝ) : Prop where
  bound (w : Node) : w.depth ≤ N → ∀ i ≤ w.depth, |g w i| ≤ K
  convex (w : Node) : w.depth < N → ∀ i ≤ w.depth,
    2 * g w i ≤
      (if i = 0 then g w.left w.left.a else g w (i-1)) +
      (if i = w.depth then g w.right w.right.a else g w (i+1))

/-- Selection conclusion for experiments indexed by p. -/
structure Stationary (m : ℕ) (v : ℕ → Node → ℝ) (U : Ultrafilter (ℕ × Node)) : Prop where
  fst : Tendsto Prod.fst (U : Filter (ℕ × Node)) atTop
  depth : Tendsto (fun x => x.2.depth) (U : Filter (ℕ × Node)) atTop
  depth_lt : ∀ᶠ x in (U : Filter (ℕ × Node)), x.2.depth < 2 ^ spanN m x.1
  lower : ∃ β : ℝ, 0 < β ∧ ∀ᶠ x in (U : Filter (ℕ × Node)), β ≤ (x.2.depth : ℝ) * v x.1 x.2
  flat (g : ℕ → Node → ℕ → ℝ) (C : ℝ) (d : ℕ)
      (hg : ∀ᶠ p in atTop, Test (2 ^ spanN m p) (g p) (C * (p+1 : ℝ)^d)) :
      ∀ ε : ℝ, 0 < ε → ∀ᶠ x in (U : Filter (ℕ × Node)), ∀ i ≤ x.2.depth, ∀ j ≤ x.2.depth,
        |g x.1 x.2 i - g x.1 x.2 j| ≤ ε

/-- Stationary selection: linear energy lower bound + scaled activity
polynomial-in-p upper bound suffice. -/
def Select : Prop :=
  ∀ (m : ℕ) (v : ℕ → Node → ℝ) (C : ℝ) (d : ℕ),
  (∀ᶠ p in atTop, (2:ℝ)^p ≤ energy (2 ^ spanN m p) (v p)) →
  (∀ᶠ p in atTop, ∀ w : Node, w.depth < 2 ^ spanN m p →
    0 ≤ v p w ∧ ((w.depth : ℝ)+1) * v p w ≤ C * (p+1 : ℝ)^d) →
  ∃ U, Stationary m v U

end OAI.NumberTheory.Langlands.LatticeModifications.Walk
