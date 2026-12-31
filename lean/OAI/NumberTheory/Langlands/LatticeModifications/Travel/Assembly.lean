module

public import Mathlib.CategoryTheory.CommSq
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Fountain
public import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Defs

/-!
# Sampling across travel domains

An assembly takes stations for the component frames to stations in the
composite frame. A probe goes from composite to bounded ultraproduct.
Designed for the travel lemma: whenever assembled stops can travel by
compatible palettes (and tempos advance), the component travel arrows are
themselves admissible at the ultraproduct, and the sampling square commutes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Travel

open CategoryTheory Supply Filter
open scoped Classical

variable {I K : Type} {J : K → Type} {U : UFrame I} {V : ∀ k, UFrame (J k)} {W : UFrame K}
variable {P N C : Type*} {P' N' : K → Type*} [Canvas P] [∀ k, Canvas (P' k)]
variable [Preorder P] [∀ k, Preorder (P' k)] [Category* C]
variable {R : Realm U P N} {R' : ∀ k, Realm (V k) (P' k) (N' k)}
variable {T : Tram N C} {T' : ∀ k, Tram (N' k) C}

/-- Assembly recipe, right to left. `R` is the assembled realm, `R'` the components. -/
structure Assembly (R : Realm U P N) (W : UFrame K) (R' : ∀ k, Realm (V k) (P' k) (N' k)) where
  π : (W.bind V).Reindex U
  merge : (∀ k, N' k) → N
  weld : P → (∀ k, P' k) → Prop

namespace Assembly

variable (S : Assembly R W R')

abbrev proj (k : K) : J k → I := fun j => S.π ⟨k, j⟩

/-- We require literal constant shapes. -/
structure Match (p : P) (p' : ∀ k, P' k) : Prop where
  left : R.pal p
  right : ∀ᶠ k in W.f, (R' k).pal (p' k)
  shape : ∀ k, shape p = shape (p' k)
  weld : S.weld p p'

structure Lift (d : Deck U) (p : P) (m : N)
    (d' : ∀ k, Deck (V k)) (p' : ∀ k, P' k) (m' : ∀ k, N' k) : Prop where
  layout : R.Layout d p
  right : ∀ᶠ k in W.f, (R' k).Station (d' k) (p' k) (m' k)
  pal : S.Match p p'
  sync : ∀ᶠ k in W.f, Deck.Sync (S.proj k) d (d' k)
  merge : m = S.merge m'

/-- Stops realizing each other across the assembly. -/
structure Span (x : Stop U P N) (x' : ∀ k, Stop (V k) (P' k) (N' k)) : Prop where
  time : R.time x.tempo
  right : ∀ᶠ k in W.f, (R' k).Apt (x' k)
  pal : S.Match x.pal (fun k => (x' k).pal)
  card : ∀ᶠ k in W.f, Card.Sync (S.proj k) x.card (x' k).card
  merge : x.data = S.merge (fun k => (x' k).data)

structure Fit : Prop where
  left : R.Valid
  right : ∀ᶠ k in W.f, (R' k).Valid
  lift {d p m d' p' m'} : S.Lift d p m d' p' m' → R.Station d p m
  agree {d} {d' : ∀ k, Deck (V k)} {m' n'} :
    (∀ᶠ k in W.f, Deck.Sync (S.proj k) d (d' k)) →
    (∀ᶠ k in W.f, (R' k).agree (d' k) (m' k) (n' k)) →
    R.agree d (S.merge m') (S.merge n')

end Assembly

/-- Family of arrows between component tram vertices. -/
abbrev Fleet (T' : ∀ k, Tram (N' k) C) (F : Face) (m : ∀ k, N' k) (G : Face) (n : ∀ k, N' k) :=
  ∀ k, (T' k).obj F (m k) ⟶ (T' k).obj G (n k)

def Fleet.Eqv {F m G n} (f g : Fleet T' F m G n) (W : UFrame K) : Prop :=
  ∀ᶠ k in W.f, f k = g k

/-- Bounded ultraproduct operation. -/
structure UP (W : UFrame K) (T' : ∀ k, Tram (N' k) C) where
  obj : Face → (∀ k, N' k) → C
  Cheap {F m G n} : Fleet T' F m G n → Prop
  map {F m G n} : Fleet T' F m G n → (obj F m ⟶ obj G n)

structure UP.Valid (B : UP W T') : Prop where
  congr {F m G n} {f g : Fleet T' F m G n} :
    B.Cheap f → Fleet.Eqv f g W → B.Cheap g ∧ B.map f = B.map g
  comp {F m G n H l} {f : Fleet T' F m G n} {g : Fleet T' G n H l} :
    B.Cheap f → B.Cheap g →
    B.Cheap (fun k => f k ≫ g k) ∧ B.map f ≫ B.map g = B.map (fun k => f k ≫ g k)
  id {F m} (f : Fleet T' F m F m) :
    B.Cheap f → (∀ᶠ k in W.f, f k = 𝟙 _) → B.map f = 𝟙 _

/-- Inverse entry (fallback reverse entry). -/
def Tram.exit (T : Tram N C) (F G : Face) (m : N) : T.obj G m ⟶ T.obj F m :=
  if _h : IsIso (T.enter F G m) then inv (T.enter F G m) else T.enter G F m

/-- Samples take assembled vertices to the bounded ultraproduct. -/
structure Probe (T : Tram N C) (B : UP W T') where
  move (F : Face) (m : N) (m' : ∀ k, N' k) : T.obj F m ⟶ B.obj F m'

namespace Probe

variable {B : UP W T'} (A : Probe T B)

structure Square {F m G n m' n'} (f : T.obj F m ⟶ T.obj G n)
    (g : Fleet T' F m' G n') : Prop where
  cheap : B.Cheap g
  sq : CommSq f (A.move F m m') (A.move G n n') (B.map g)

/-- The no-later condition for isomorphism of horizontal inclusions. -/
def NoLater (d e : Deck U) : Prop := ∃ a ∈ d, ∀ c ∈ e, c.tempo ≤ a.tempo

/-- Laws needed for travel comparisons. -/
structure Valid (S : Assembly R W R') : Prop where
  fit : S.Fit
  left : T.Valid R
  right : ∀ᶠ k in W.f, (T' k).Valid (R' k)
  up : B.Valid
  horiz {d p m d' p' m' e q n e' q' n' b b'} :
    S.Lift d p m d' p' m' → S.Lift e q n e' q' n' → S.Match b b' →
    R.Inc d p m e q n → R.Active d p b → R.Active e q b →
    (∀ᶠ k in W.f, (R' k).Inc (d' k) (p' k) (m' k) (e' k) (q' k) (n' k) ∧
      (R' k).Active (d' k) (p' k) (b' k) ∧ (R' k).Active (e' k) (q' k) (b' k)) →
    A.Square (T.incl (shape b) m n) (fun k => (T' k).incl (shape b) (m' k) (n' k)) ∧
    (NoLater d e → (∀ᶠ k in W.f, NoLater (d' k) (e' k)) →
      B.Cheap (fun k => (T' k).back (shape b) (m' k) (n' k)))
  vert {d p m d' p' m' b b' c c'} :
    S.Lift d p m d' p' m' → S.Match b b' → S.Match c c' →
    R.Active d p b → R.Active d p c → b ≤ c →
    (∀ᶠ k in W.f, (R' k).Active (d' k) (p' k) (b' k) ∧
      (R' k).Active (d' k) (p' k) (c' k) ∧ b' k ≤ c' k) →
    A.Square (T.enter (shape b) (shape c) m)
      (fun k => (T' k).enter (shape b) (shape c) (m' k)) ∧
    B.Cheap (fun k => (T' k).exit (shape b) (shape c) (m' k))

end Probe

/-- Travel between given faces. -/
def Tram.between (T : Tram N C) (R : Realm U P N)
    (x y : Stop U P N) {F G} (e : F = x.face) (g : G = y.face) :
    T.obj F x.data ⟶ T.obj G y.data := by
  subst F G
  exact T.travel R x y

def Assembly.Span.between {S : Assembly R W R'} {x x' y y'}
    (h : S.Span x x') (l : S.Span y y') (T' : ∀ k, Tram (N' k) C) :
    Fleet T' x.face (fun k => (x' k).data) y.face (fun k => (y' k).data) :=
  fun k => (T' k).between (R' k) _ _ (h.pal.shape k) (l.pal.shape k)

end OAI.NumberTheory.Langlands.LatticeModifications.Travel
