module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.District
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Tranche

/-!
Actual KH horizontal receipts. At a District and a year trajectory hosting
that geometry, the `Paid` criterion permits activation through any Gallery,
and comparison *across* paid trajectories on the same Terrain.

* `Oriel` for clients.
* `Bonded` for establishing payment via auction. (Clients can ignore this.)
* For use with a Lounge, see Quarters.

This is an interface file.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Filigree

open Filter Supply PIT KH
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}

section Campaign
variable {p : Nat.Primes} {l : S.Scope p}

variable {g : Rise l Unit} (a : District g)
  {I : Type} {U : UFrame I} {y : ℕ → S.QuakeShape}

/-- Campaign at which the Legend and KH buyer will be invoked.
`f` is the unary Priest's face; `F'` can be wider. -/
structure Campaign (D : Daylight S) (H : Legend.Patch l)
    (d : Deck U) (T : I → Terrain l y) (F' f : Face) (j : ℕ) (K : Set S.clock.Color) : Prop where
  sound : a.Sound D H
  host : Host g U T f j K
  sub : f ⊆ F'
  fitting : Terrain.Fitting U F' T
  under : d.Under F'
  covers : d.Covers f

end Campaign

namespace District

variable {g : Rise l Unit} (a : District g)
  {I : Type} {U : UFrame I} {y : ℕ → S.QuakeShape}

/-- Positive part of the excess over forecast tends to zero. -/
def Balanced (U : UFrame I) (T : I → Terrain l y) (b : ℚ)
    {w : I → Sigils} (v : ∀ i, o.Cuts S (w i)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f,
    rk (v i) ≤
      (a.rent ((T i).sched.pigment (w i).forget) b + ε) * (T i).unit B.gears (w i)

def Paid (d : Deck U) (T : I → Terrain l y) (f : Face) (j : ℕ) (K : Set S.clock.Color)
    (v : I → Ribbon o S) : Prop :=
  (∀ i w, v i 0 w = ⊥) ∧
  ∃ (M : Type) (s : Coffer g M) (k : M × Lift → I → Ribbon o S),
    a.Cut s ∧ ∀ {x b A n}, Tier d f 3 x A n → XP.Live f (a.rate K) x b → 0 < b →
      let w := glyph d A
      Balanced a U T b (fun i => v i b (w i)) ∧
      ∀ m, (∀ᶠ i in U.f, k m i b (w i) ≤ v i b (w i)) ∧
        WaxYears d T ((s.mint m).fleck T j) b (fun i => k m i b (w i))

end District

section Issuing

/-- Annual ribbons good for all possible slots of a fixed shape, at every Deck.
(The same receipt can even be used in different campaigns.) -/
def Sells (o : Outpost B) {l : S.Scope o.p} (D : Daylight S) (H : Legend.Patch l) : Prop :=
  ∀ {g : Rise l Unit} (a : District g), a.Sound D H →
    ∃ r : ∀ {y}, Terrain l y → Ribbon o S,
      (∀ {y} (t : Terrain l y) w, r t 0 w = ⊥) ∧
      ∀ {I : Type} {U : UFrame I} {y} {d : Deck U} {T : I → Terrain l y} {F' f j K},
        Campaign a D H d T F' f j K → a.Paid d T f j K (fun i => r (T i))

structure Shrine (o : Outpost B) {l : S.Scope o.p} (D : Daylight S)
    (H : Legend.Patch l) : Prop where
  redeem {g : Rise l Unit} {a : District g}
    {I : Type} {U : UFrame I} {y} {d : Deck U} {T : I → Terrain l y}
    {F' f j K} {v : I → Ribbon o S} :
    Campaign a D H d T F' f j K → a.Paid d T f j K v →
    ∀ {P} {b : Gallery P}, a.Shows H b →
      Holds H d T F' P j ∧
      ∀ n, Fief D (a.site b n) d T f j (a.rate K) v 3
  ahead {g : Rise l Unit} {a a' : District g}
    {I : Type} {U : UFrame I} {y} {d : Deck U} {T : I → Terrain l y}
    {F' F'' f j K K'} {v v' : I → Ribbon o S} {x b} :
    Campaign a D H d T F' f j K → a.Paid d T f j K v →
    Campaign a' D H d T F'' f j K' → a'.Paid d T f j K' v' →
    (∀ z : ℝ, 0 < z → a.toll z ≤ a'.toll z) →
    XP.Live f (a.rate K) x b → XP.Live f (a'.rate K') x b →
    Ahead d T f v v' x b b

structure Oriel (o : Outpost B) {l : S.Scope o.p} (D : Daylight S) (H : Legend.Patch l)
    : Prop extends Shrine o D H where
  sells : Sells o D H

def Bonded (o : Outpost B) {l : S.Scope o.p} (D : Daylight S) (H : Legend.Patch l) : Prop :=
  ∀ {g : Rise l Unit} {a : District g}
    {I : Type} {U : UFrame I} {y} {d : Deck U} {T : I → Terrain l y} {F' f j K},
    Campaign a D H d T F' f j K →
    ∀ {M} (s : Coffer g M), a.Cut s →
    ∀ {x b A n}, Tier d f 3 x A n → XP.Live f (4*a.rate K) x b → 0 < b →
      ∀ k : M × Lift → ∀ i, o.Cuts S (glyph d A i),
        (∀ m, WaxYears d T ((s.mint m).fleck T j) b (k m)) →
          ∀ R : Finset (M × Lift),
            a.Balanced U T b (fun i => R.sup fun m => k m i)

end Issuing

end OAI.NumberTheory.Langlands.LatticeModifications.Filigree
