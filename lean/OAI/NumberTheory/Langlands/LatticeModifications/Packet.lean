module

public import OAI.NumberTheory.Langlands.GenericTensor
public import OAI.NumberTheory.Langlands.TensorSb
public import OAI.NumberTheory.Langlands.LatticeModifications.AnchorStage
public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Box

import OAI.NumberTheory.Langlands.LatticeModifications.Cased

/-!
# Two slots at one epoch: packet test

A packet is a Cartesian array of eligible unary poses.
We give criteria for holding receipt gaps down:

* Sufficient to hold down gaps of arrays, through long windows.
* Necessary: success on a finite set of fares implies control
  of array gaps (at slightly smaller aperture).

The tests are allowed any **fixed** size budget; the gap
bound must be uniform in this budget.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type}
open Filter
open scoped Ac
namespace Anchor

open CategoryTheory.Langlands

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
variable {a : S.QuakeShape}
variable {b : Banner l a} {g : Stage R p I} {r : Station I l (fun _ => a)}
  {X Y A : Badges}

namespace Stage

variable (g r X Y)

abbrev PairCuts := ∀ i : I, Sb (gen _ ((g.cap r X).bundle i ⊗ₒ (g.cap r Y).bundle i))

abbrev fee (i : I) := (g.cap r X).unit i * (g.cap r Y).unit i

def pool {i : I} {n : ℕ} (W : ℝ) (x : Fin n → r.poses X i) :
    Sb (win W ((g.cap r X).bundle i)) :=
  Finset.univ.sup fun k => genRed W ((g.cap r X).cut i (x k))

def Pays (B : ℝ) (i : I) (n : ℕ) : Prop :=
  n * (g.cap r X).mass i ≤ B * (g.cap r X).unit i

/-- Gap per unit width. -/
def loss (z : g.PairCuts r X Y) {i : I} {m n : ℕ} (W : ℝ)
    (x : Fin m → r.poses X i) (y : Fin n → r.poses Y i) : ℝ :=
  gap ((g.pool r X W x).tensor (g.pool r Y W y)) (genRed W (z i)) / W

end Stage

variable (b g r X Y)

/-- All arrays in one year. -/
def Covers (z : g.PairCuts r X Y) (p₀ : Portico S)
    (j δ ε B : ℝ) (i : I) (W : ℝ) : Prop :=
  ∀ c : b.Centers r.v, b.Near (r.v i) δ (c i) →
  ∀ (m n : ℕ), g.Pays r X B i m → g.Pays r Y B i n →
  ∀ (x : Fin m → r.poses X i) (y : Fin n → r.poses Y i),
  (∀ k, x k ∈ r.spot X (b.left p₀ c) i (W/j)) →
  (∀ k, y k ∈ r.spot Y (b.right p₀ c) i (W/j)) →
  g.loss r X Y z W x y ≤ ε * g.fee r X Y i

def Packed (U : UFrame I) (z : g.PairCuts r X Y) (p₀ : Portico S)
    (j δ ε : ℝ) : Prop :=
  ∀ B > 0, ∀ᶠ i in U.f, ∀ W ≥ 1, Covers b g r X Y z p₀ j δ ε B i W

def PackedLong (U : UFrame I) (z : g.PairCuts r X Y) (p₀ : Portico S)
    (j δ ε : ℝ) : Prop :=
  ∀ B > 0, ∀ᶠ i in U.f, ∀ᶠ W in atTop, Covers b g r X Y z p₀ j δ ε B i W

variable {b g r X Y}

namespace Printer
variable (P : Printer b g r X Y)

def ticket (p₀ : Portico S) (q : Fare) (c : b.Centers r.v) :
    g.PairCuts r X Y :=
  fun i => (P.x (b.left p₀ c) q.1 i).tensor (P.z (b.right p₀ c) q.2 i)

def Kept (U : UFrame I) (z : g.PairCuts r X Y) (p₀ : Portico S)
    (q : Fare) (δ ε : ℝ) : Prop :=
  ∀ c : b.Centers r.v, (∀ᶠ i in U.f, b.Near (r.v i) δ (c i)) →
  ∀ᶠ i in U.f, gap (P.ticket p₀ q c i) (z i) ≤ ε * g.fee r X Y i

structure PacketLaw (U : UFrame I) : Prop where
  of_packed (z) {p₀ : Portico S} (read : b.Reads p₀) {j δ ε η : ℝ}
    (hj : j ∈ Set.Ioo 0 b.j) (hd : 0 < δ) {q : Fare} (fit : q.Fits j)
    (lt : η < ε * (1 - (q.1+q.2) / j)) :
    PackedLong b g r X Y U z p₀ j δ η → P.Kept U z p₀ q δ ε
  packed (z) {p₀ : Portico S} (read : b.Reads p₀) {j δ ε η : ℝ}
    (hj : j ∈ Set.Ioo 0 b.j) (hd : 0 < δ) {G : Finset Fare}
    (grid : GridSet j b.j G) (lt : G.card * η < ε) :
    (∀ q ∈ G, P.Kept U z p₀ q δ η) →
      Packed b g r X Y U z p₀ j δ ε

end Printer

def PacketTheorem [Serre.Available.{0}] : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
    {a : S.QuakeShape} {b : Banner l a} {K : LabelKit} {R : RateAtlas K}
    {I : Type} {g : Stage R p I} [∀ i, StarTensor (g.C i)] [∀ i, WindowTensor (g.C i)]
    [∀ i, Subsingleton (Eval (g.C i))]
    {r : Station I l (fun _ => a)} {X Y : Badges}
    {P : Printer b g r X Y} {U : UFrame I} [U.CI],
    P.Issues U → P.PacketLaw U

end Anchor

/-! ## Tiers for testing -/

open Tags.String

theorem Blot.spot_tier (b : Blot S) {a : S.QuakeShape} (x : l.RootDay a)
    (hb : S.clock.Native p (a.order false) b.w) :
    ∃ n, ∀ tag {δ t}, 0 < δ → 0 < t →
      let q : l.Quake := ⟨a,tag⟩
      ∀ z : q.String false, Synch δ x z → ∀ y ∈ b.spot z t, y.Tier n := by
  obtain ⟨m,hm⟩ := x.exists_bounded
  obtain ⟨n,hlev⟩ := b.trace_level
  refine ⟨max m.toNat n, fun _ _ _ hd ht z s y w => ?_⟩
  exact ⟨S.levels.subset (le_max_right ..) (hlev w.2),
    y.alsoBounded ((w.1.stringBounded_iff hb ht).mp
      ((s.bounded_iff hd).mp (hm.weaken (by omega))))⟩

end OAI.NumberTheory.Langlands.LatticeModifications
