module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Cushion
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.Mult
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Slots

/-!
# PG: physical Cushion price
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge
open PIT Supply Cuisine Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I} {s : Station I}

/-- The standard fusion pattern. -/
def fusion (M : Machine I) (X Y : Batch M.N) : Pattern M X Y (X.mul Y) :=
  fun i => M.mult i (X i) (Y i)

/-- A pair ticket. No positivity required. -/
structure Beat (M : Machine I) (s : Station I) (S T : Finset ℕ) (x y : Qty)
    (a b : ℝ) (X Y : Batch M.N) : Prop where
  left : ∃ u m, Swell M (s.onSlots S) x X u m a
  right : ∃ v n, Swell M (s.onSlots T) y Y v n b
  both : ∃ w r c, Swell M s (x+y) (X.mul Y) w r c

variable {p : Lamps M} [Serre.Available.{0}] {Z : Type}


/-- Package the two prices in Cushion for a physical rate `t`. -/
def Physical {U : UFrame I} (X Y : Batch M.N) (K : Sb (meal U p (X.mul Y)))
    (t δ : ℝ) : Prop :=
  Cushion (fusion M X Y) K (t * len _ (meal U p Y))
    (δ * len _ (meal U p X) * (t * len _ (meal U p Y)))

/-- Physical gap estimate at a price: for every ticket, size is rate * length(Y).
This formula is designed to be invariant across era moves. -/
def PG (s : Station I) (r : Recipe s.U p Z) (z : Z) (S T : Finset ℕ) (x y : Qty)
    (t δ : ℝ) : Prop :=
  ∀ {a b X Y}, 0 < a → 0 < b → Beat M s S T x y a b X Y →
    Physical X Y (r.k (x+y) _ z) t δ

/-- Gate input at a price: for every *pair of masses*, one ticket with ignition. -/
def Burner (s : Station I) (r : Recipe s.U p Z) (z : Z) (S T : Finset ℕ) (x y : Qty)
    (t δ : ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → ∃ X Y, Beat M s S T x y a b X Y ∧
    Ignites (fusion M X Y) (r.k (x+y) _ z) (t * len _ (meal s.U p Y)) δ


/-- Consequences of path movement at one width pair. The masses need not be positive. -/
structure Drifts (s : Station I) (r : Recipe s.U p Z) (S T : Finset ℕ) (x y : Qty)
    : Prop where
  /-- Movement X alone. One path works for **all masks**. -/
  moveX {a b X X' Y} (h : Beat M s S T x y a b X Y) (k : Beat M s S T x y a b X' Y) :
    ∃ u, ChangesX s.U p (fusion M X Y) (fusion M X' Y) u ∧
      ∀ z, u.hom.push (r.k (x+y) _ z) = r.k (x+y) _ z
  /-- Movement of both tickets. Fresh Y support available. -/
  move {a b X Y X' Y'} (h : Beat M s S T x y a b X Y) (k : Beat M s S T x y a b X' Y')
    (t : Region M) : BankZone s.U t →
    ∃ u v, ChangesY s.U p t (fusion M X Y) (fusion M X Y') u ∧
      ChangesX s.U p (fusion M X Y') (fusion M X' Y') v ∧
      ∀ z, (u.trans v).hom.push (r.k (x+y) _ z) = r.k (x+y) _ z

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
