module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Shooting
public import OAI.NumberTheory.Langlands.LatticeModifications.LanderPostage
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor

/-!
# Static scene

Shooting at one terrain. Pose readings, raw pricing floor at a spire.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter Supply Costume Emission Lander Custodian
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {t : Terrain l y}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {σ : Script} {P : Plate l E σ}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}
  {s : Spire l} {Ω : Set (Offset S.n F)}

def blank (g : Mirror.Gear) (M : Type*) (X : g.N) : Account g M X :=
  ⟨X,0,Empty,fun _ => ∅, Empty.elim,Empty.elim,1,1,1,one_pos,one_pos,one_pos⟩

structure Still (_x : Tape P D) (U : UFrame I) (_t : Terrain l y) where
  d : Deck U
  m : (σ.theme I).Records
  W : ℝ
  e : I → ℝ
  flap : I → Option Tray

namespace Still

variable (a : Still x U t) (H : Fleet R p)

abbrev shot : Shooting x U y :=
  { a with T := fun _ => t }


abbrev wheel (g : Face) (k : PIT.Dials I) := (a.shot.station g).dial k

variable {Z : Finset ℕ} {M : Type*}

/-- Booklet charged on any slot reading. Outside the given slots use blank pages. -/
def read (loc : ∀ {J : Finset ℕ}, J = Z → t.venue.Pose J → M) :
    Booklet a.shot.h a.shot.b M where
  page A i :=
    if h : A.slots = Z then (a.shot.series i).acct t (H.ore S) A (loc h)
    else blank _ _ _

variable (loc : ∀ {J}, J = Z → t.venue.Pose J → M)

lemma page {A : Badges} (h : A.slots = Z) (i : I) :
    (a.read H loc).page A i = (a.shot.series i).acct t (H.ore S) A (loc h) :=
  dite_eq_left h

lemma reg (V : UFrame I) {A : Badges} (h : A.slots = Z) :
    (a.read H loc).wallet V A =
      Spark.reg a.shot.series V a.shot.T (H.ore S) A (fun _ => loc h) :=
  congrArg Register.mk (funext (a.page H loc h))

lemma stores : a.shot.Stores H Z (a.read H loc) :=
  fun _ h i => ⟨_,a.page H loc h i⟩

variable (v : s.Stays t.venue)

abbrev atOne (side : Bool) {J} (h : J = {s.slot side}) : t.venue.Pose J → s.q.Pair :=
  v.single side (h.symm ▸ Finset.mem_singleton_self _)

abbrev single (side : Bool) : Booklet a.shot.h a.shot.b s.q.Pair :=
  a.read H (atOne v side)

abbrev both : Booklet a.shot.h a.shot.b s.Pair :=
  a.read H v.both


/-- Price floor at a spire. `Z` and `raw` do not depend on the peak mask or Eagle. -/
@[instance_reducible]
def floor (e : Eagle s Ω) (lit : a.shot.run.Lit) (g : Face) (k : PIT.Dials I) :
    Floor (a.wheel g k) a.shot.h e where
  D := a.d
  lit := lit
  W := a.W
  b := a.shot.b
  c := a.shot.rates H
  Z := a.both H v
  uni side := a.shot.booklet H (e.P.legend y (s.slot side))
  raw := a.single H v
  color side := (e.P.legend y (s.slot side)).paint t _

lemma unary (e : Eagle s Ω) (lit : a.shot.run.Lit) (g : Face) (k : PIT.Dials I)
    (side : Bool) :
    (a.floor H v e lit g k).unary side =
    (a.shot.period H (g.onSlots {s.slot side}) (e.P.legend y (s.slot side)) t lit).dial k :=
  rfl

end Still
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
