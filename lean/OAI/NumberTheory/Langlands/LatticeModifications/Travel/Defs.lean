module

public import Mathlib.CategoryTheory.Iso
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck

/-!
# Horizontal travel

Paper 4 (`slow`) / Paper 5 (`entry`). Formal route calculus for moving
between systems with compatible speeds, colors and assemblies. Stop = endpoint (a single lane,
at a certain speed and palette). Station = data prepared on a joint
deck. Palette includes geometry such as clocks; here only its underlying
shape (set of color names) and the compatibility order play a role.

Minimal assumptions to prove path independence:
* Palette-base and speed properties.
* Extension property for preparations.
* Arrow calculus for inclusion of substations, and entry maps for faces.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Travel
open CategoryTheory Supply
open scoped Classical

class Canvas (P : Type*) where
  shape : P → Face

export Canvas (shape)

/-- Design of `s`, regime of `t`. -/
def hybrid {I : Type} {U : UFrame I} (s t : Tempo U) : Tempo U :=
  ⟨s.design, t.regime⟩

/-- Domain of preparation.
`P`: palettes,
`N`: data records (e.g. representing the categories prepared). -/
structure Realm {I : Type} (U : UFrame I) (P N : Type*) where
  pal : P → Prop
  time : Tempo U → Prop
  works : Deck U → P → N → Prop
  agree : Deck U → N → N → Prop

/-- Category-valued construction on data records.
Operations totalized for convenience (arrows need only make sense on
valid comparisons). -/
structure Tram (N C : Type*) [Category* C] where
  obj : Face → N → C
  enter (F G : Face) (m : N) : obj F m ⟶ obj G m
  incl (F : Face) (m n : N) : obj F m ⟶ obj F n

structure Stop {I : Type} (U : UFrame I) (P N : Type*) where
  pal : P
  tempo : Tempo U
  name : ℕ
  data : N

variable {I : Type} {U : UFrame I}
variable {P N C : Type*} [Canvas P] [Preorder P] [Category* C]

namespace Stop

abbrev face (x : Stop U P N) : Face :=
  shape x.pal

def card (x : Stop U P N) : Card U :=
  ⟨x.tempo, x.face, x.name⟩

end Stop

namespace Realm
variable (R : Realm U P N)

/-- Layout has a top palette; cards also allowed for subpalettes. -/
structure Layout (d : Deck U) (p : P) : Prop where
  pal : R.pal p
  valid : d.Valid
  time : ∀ a ∈ d, R.time a.tempo
  small : ∀ a ∈ d, ∃ b, R.pal b ∧ b ≤ p ∧ shape b = a.shape
  top : ∃ a ∈ d, a.shape = shape p

/-- Station: preparation on such a layout. -/
structure Station (d : Deck U) (p : P) (m : N) : Prop extends R.Layout d p where
  works : R.works d p m

/-- Can run the whole deck on a common subpalette. -/
structure Active (d : Deck U) (p b : P) : Prop where
  pal : R.pal b
  le : b ≤ p
  covers : d.Covers (shape b)

/-- Inclusion extending preparations already done. -/
structure Inc (d : Deck U) (p : P) (m : N) (d' : Deck U) (p' : P) (m' : N) : Prop where
  src : R.Station d p m
  tgt : R.Station d' p' m'
  deck : d ⊆ d'
  pal : p ≤ p'
  agree : R.agree d m m'

/-- Given a finite chain of comparisons of palettes we can compare
them through a cone (after monotonically enlarging). Typically: add
a common fresh palette, disjoint from all existing color names. -/
def Joined : Prop :=
  ∀ S : Finset P, S.Nonempty → (∀ p ∈ S, R.pal p) →
    ∃ a b, R.pal a ∧ (∀ p ∈ S, R.pal (b p) ∧ p ≤ b p ∧ a ≤ b p) ∧ MonotoneOn b S

/-- Laws including finite extension property for compatible
preparations on subdecks: given a finite list of such prescriptions,
if the data agree on all nonempty intersections, we can accommodate
them simultaneously. -/
structure Valid : Prop where
  joined : R.Joined
  shape_mono : ∀ {p q}, R.pal p → R.pal q → p ≤ q → shape p ⊆ shape q
  tempo : ∀ {t}, R.time t → t.Valid
  mix : ∀ {s t}, R.time s → R.time t → s ≤ t → R.time (hybrid s t)
  equiv : ∀ d, Equivalence (R.agree d)
  extend {d p} : R.Layout d p →
    ∀ S : Finset (Deck U × N),
      (∀ x ∈ S, x.1 ⊆ d ∧ ∃ q ≤ p, R.Station x.1 q x.2) →
      (∀ x ∈ S, ∀ y ∈ S, (x.1 ∩ y.1).Nonempty → R.agree (x.1 ∩ y.1) x.2 y.2) →
      ∃ n, R.Station d p n ∧ ∀ x ∈ S, R.agree x.1 x.2 n

/-- Valid stop. -/
def Apt (x : Stop U P N) : Prop :=
  R.Station {x.card} x.pal x.data

/-- Pair suitable for direct comparison in one deck. -/
structure Link (x y : Stop U P N) : Prop where
  src : R.Apt x
  tgt : R.Apt y
  step : x.tempo.Step y.tempo
  pal : x.pal ≤ y.pal
  ne : x.name ≠ y.name

/-- Tile: one simultaneous preparation for the pair. -/
structure Tile (x y : Stop U P N) (n : N) : Prop extends R.Link x y where
  station : R.Station {x.card, y.card} y.pal n
  agree₁ : R.agree {x.card} x.data n
  agree₂ : R.agree {y.card} y.data n

end Realm

namespace Tram

variable (T : Tram N C) (R : Realm U P N)

/-- Tram respects all inclusions and changes of face,
with isomorphisms for face-entry and when new lanes do not run later. -/
structure Valid : Prop where
  valid : R.Valid
  incl_comp {d p m d' p' m' d'' p'' m'' b} :
    R.Inc d p m d' p' m' → R.Inc d' p' m' d'' p'' m'' →
    R.Active d p b → R.Active d' p' b → R.Active d'' p'' b →
    T.incl (shape b) m m' ≫ T.incl (shape b) m' m'' = T.incl (shape b) m m''
  incl_iso {d p m d' p' m' b} :
    R.Inc d p m d' p' m' →
    R.Active d p b → R.Active d' p' b →
    (∃ a ∈ d, ∀ c ∈ d', c.tempo ≤ a.tempo) →
    IsIso (T.incl (shape b) m m')

  enter_comp {d p m b c a} :
    R.Station d p m → R.Active d p b → R.Active d p c → R.Active d p a →
    b ≤ c → c ≤ a →
    T.enter (shape b) (shape c) m ≫ T.enter (shape c) (shape a) m =
      T.enter (shape b) (shape a) m
  enter_iso {d p m b c} :
    R.Station d p m → R.Active d p b → R.Active d p c → b ≤ c →
    IsIso (T.enter (shape b) (shape c) m)
  comm {d p m d' p' m' b c} :
    R.Inc d p m d' p' m' →
    R.Active d p b → R.Active d p c → R.Active d' p' b → R.Active d' p' c → b ≤ c →
    T.incl (shape b) m m' ≫ T.enter (shape b) (shape c) m' =
      T.enter (shape b) (shape c) m ≫ T.incl (shape c) m m'

abbrev atStop (x : Stop U P N) : C := T.obj x.face x.data

def fallback (x y : Stop U P N) : T.atStop x ⟶ T.atStop y :=
  T.enter x.face y.face x.data ≫ T.incl y.face x.data y.data

def back (F : Face) (m n : N) : T.obj F n ⟶ T.obj F m :=
  if _ : IsIso (T.incl F m n) then inv (T.incl F m n) else T.incl F n m

/-- Direct arrow with a tile witness. -/
def direct (x y : Stop U P N) (n : N) : T.atStop x ⟶ T.atStop y :=
  T.incl x.face x.data n ≫ T.back x.face y.data n ≫ T.enter x.face y.face y.data

/-- Path of direct arrows. Can also invert at fixed tempo. -/
inductive Road : (x y : Stop U P N) → (T.atStop x ⟶ T.atStop y) → Prop
  | edge {x y n} (h : R.Tile x y n) : Road x y (T.direct x y n)
  | refl {x} (h : R.Apt x) : Road x x (𝟙 _)
  | symm {x y} {f : T.atStop x ⟶ T.atStop y} [IsIso f] (e : x.tempo = y.tempo)
      (h : Road x y f) : Road y x (inv f)
  | trans {x y z f g} (h : Road x y f) (k : Road y z g) : Road x z (f ≫ g)

/-- The travel arrow; canonical between valid stops of increasing tempo. -/
def travel (x y : Stop U P N) : T.atStop x ⟶ T.atStop y :=
  letI : Nonempty (T.atStop x ⟶ T.atStop y) := ⟨T.fallback x y⟩
  Classical.epsilon (T.Road R x y)

end Tram

end OAI.NumberTheory.Langlands.LatticeModifications.Travel
