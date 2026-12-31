module

public import Mathlib.CategoryTheory.CommSq
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Fountain
public import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Defs

/-!
# Prisms

Arrows commuting with horizontal travel across repeats or procedures.
The relevant lifting property is **finite**! To compare arbitrary stops
of the two worlds, at arbitrary compatible speeds, it suffices to be
able to lift tiles with two disjoint prescriptions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Travel

open CategoryTheory Supply
open scoped Classical

variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {P P' N N' C : Type*} [Canvas P] [Canvas P']
variable [Preorder P] [Preorder P'] [Category* C]
variable {R : Realm U P N} {R' : Realm V P' N'}
variable {T : Tram N C} {T' : Tram N' C}

/-- A procedure lifting stations from one travel domain to another. -/
structure Seam (R : Realm U P N) (R' : Realm V P' N') where
  f : V.Reindex U
  /-- Compatible palettes. -/
  weld : P → P' → Prop
  /-- Compatible stations (always over synchronized decks). -/
  lifts : Deck U → N → Deck V → N' → Prop

/-- Arrow family for procedures (independent of domain where valid). -/
structure Port (T : Tram N C) (T' : Tram N' C) where
  move (F : Face) (m : N) (m' : N') : T.obj F m ⟶ T'.obj F m'

namespace Seam

variable (S : Seam R R')

/-- Matched palettes. -/
structure Match (p : P) (p' : P') : Prop where
  left : R.pal p
  right : R'.pal p'
  shape : shape p = shape p'
  weld : S.weld p p'

structure Lift (d : Deck U) (p : P) (m : N) (d' : Deck V) (p' : P') (m' : N') :
    Prop where
  src : R.Station d p m
  tgt : R'.Station d' p' m'
  pal : S.Match p p'
  sync : Deck.Sync S.f d d'
  lifts : S.lifts d m d' m'

/-- A lift at a stop. -/
structure Span (x : Stop U P N) (x' : Stop V P' N') : Prop where
  left : R.Apt x
  right : R'.Apt x'
  weld : S.weld x.pal x'.pal
  card : Card.Sync S.f x.card x'.card
  lifts : S.lifts {x.card} x.data {x'.card} x'.data

/-- Can reach a common pair of palettes. -/
def Connected : Prop :=
  ∀ ⦃p p' q q'⦄, S.Match p p' → S.Match q q' →
    ∃ a a' b b' c c', S.Match a a' ∧ S.Match b b' ∧ S.Match c c' ∧
      p ≤ b ∧ p' ≤ b' ∧ a ≤ b ∧ a' ≤ b' ∧
      q ≤ c ∧ q' ≤ c' ∧ a ≤ c ∧ a' ≤ c'

/-- Extension properties needed for travel. -/
structure Fit : Prop where
  left : R.Valid
  right : R'.Valid
  connected : S.Connected
  /-- Lift a single stop. -/
  has_lift {x p' t'} : R.Apt x → S.Match x.pal p' →
    R'.time t' → Tempo.Sync S.f x.tempo t' →
    ∃ m', S.Span x ⟨p', t', x.name, m'⟩
  /-- Lift a tile extending prescribed lifts on its vertices. -/
  tile {x x' y y' n} : S.Span x x' → S.Span y y' →
    R.Tile x y n → R'.Link x' y' →
    ∃ n', R'.Tile x' y' n' ∧ S.lifts {x.card, y.card} n {x'.card, y'.card} n'

end Seam

namespace Port

variable (A : Port T T')

/-- Using a face equality. -/
def across {F F' : Face} (e : F = F') (m : N) (m' : N') : T.obj F m ⟶ T'.obj F' m' :=
  e ▸ A.move _ m m'

abbrev along {S : Seam R R'} {x x'} (h : S.Span x x') :
    T.atStop x ⟶ T'.atStop x' :=
  A.across h.card.shape x.data x'.data

structure Valid (S : Seam R R') : Prop where
  left : T.Valid R
  right : T'.Valid R'
  fit : S.Fit
  /-- Compatibility with inclusions, over a common subpalette. -/
  incl {d p m d' p' m' e q n e' q' n' b b'} (x : S.Lift d p m d' p' m')
    (y : S.Lift e q n e' q' n') (h : S.Match b b') :
    R.Inc d p m e q n → R'.Inc d' p' m' e' q' n' →
    R.Active d p b → R'.Active d' p' b' → R.Active e q b → R'.Active e' q' b' →
    CommSq (T.incl (shape b) m n) (A.across h.shape m m')
      (A.across h.shape n n') (T'.incl (shape b') m' n')
  /-- Compatibility with entry. -/
  enter {d p m d' p' m' b b' c c'} (x : S.Lift d p m d' p' m')
    (h : S.Match b b') (k : S.Match c c') :
    R.Active d p b → R'.Active d' p' b' → R.Active d p c → R'.Active d' p' c' →
    b ≤ c → b' ≤ c' →
    CommSq (T.enter (shape b) (shape c) m) (A.across h.shape m m')
      (A.across k.shape m m') (T'.enter (shape b') (shape c') m')

end Port

end OAI.NumberTheory.Langlands.LatticeModifications.Travel
