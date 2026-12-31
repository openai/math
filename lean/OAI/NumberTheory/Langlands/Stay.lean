module

public import OAI.NumberTheory.Langlands.Vase
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Chief
public import OAI.NumberTheory.Langlands.Cloud.CloudScalar
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Venue
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sunday

/-!
# Paid static seasons

A claim is made for the year with the **many gates**
of the chosen counter. Use the radiation tick from the
passive scalar; this uniform syntax will be helpful when
comparing D seasons with their EP replicas.
-/

@[expose] public section
noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}

/-- Liberal firing at a single office, added to old. -/
@[instance_reducible]
def Edict.grant (e : Edict M D ι) (o : Office M D) : Edict M D ι :=
  { e with fired := fun k p f => e.fired k p f ∨ o.Pays e.st e.st.Open k p f }

end OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace OAI.NumberTheory.Langlands.LatticeModifications.Place

open scoped Ac

variable [Wires.ExtensionKit.{0,0}]
variable {B : Backdrop} [QLinear B.N]

namespace Podium

variable (a : Podium B)

def token (d : ℝ) : Mor (tUnit a.armor.B.N) (tUnit a.armor.B.N) :=
  letI := a.minusQ
  a.A.op.tick d _

lemma acts (d : ℝ) (X : a.armor.B.N) :
    letI := a.minusQ
    (tLUnit X).inv ≫ₐ a.token d ▷ₐ X ≫ₐ (tLUnit X).hom = a.A.op.tick d X := by
  let := a.minusQ
  dsimp only [token]
  rw [a.A.op.tick_wr,a.A.op.tick_natural,← Mor.seq_assoc,IsoA.inv_hom,Mor.aid_seq]

end Podium

end OAI.NumberTheory.Langlands.LatticeModifications.Place

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Place Supply PIT Mitten Lander Custodian Epic Mirror Teller Wall Cabinet
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} (s : g.Shop)
variable {f : Face}
variable {R : Roster} {K : Wall.Shape R} {Q : Counter K f}

namespace Rise
variable {x : Rise l y I} {r : x.Forms t}
variable (x)

/-- Paid radiation uses passive ticking. -/
def solar (r : x.Forms t) (H) : Radiation (x.run t s H) r :=
  fun d => ⟨fun i _ => (t.here (x.host i)).token d⟩

omit [VelocityKit] in
lemma radiant (r : x.Forms t) (H) : Radiant (x.solar s r H) := by
  intro d _ i X
  refine (congrArg _ ((t.here (x.host i)).acts d X)).trans ?_
  rfl

variable {x s}

@[instance_reducible]
def fill {H} (A : Deposit (r.station U f) ((x.run t s H).month r) Q) :
    (Season.paid H).Vase s r U f Q.Yaw Q.ι where
  duo := A.office.duo
  head := Q.ledger.heading
  orders := ((A.edict ((x.dYears t s).wharf r U f)).grant A.office).toOrders

end Rise


variable {s} {z : Island l y} {Z : Finset ℕ} {σ : Type}
variable {L : Legend l y Z σ}
variable {Flt : Fleet B.rates p} {w : m.Warranty s l Flt}

/-- Fixed parameters of a paid maze. -/
structure Maze (t : Timbral m) (w : m.Warranty s l Flt) (z : Island l y)
    (L : Legend l y Z σ) (Q : Counter K f) where
  chief : Chief t g z L
  price : L.O.Prices Q

namespace Maze

/-- Admissible palette over this island. -/
structure Key (M : Maze t w z L Q) : Prop where
  healthy : Q.Healthy
  tiler : M.price.Tiler
  paint (u) : L.paint z.v.base f u = M.price.pigment u
  ends (e u) : L.paint (z.T e) f u = M.price.pigment u

/-- Deck, cabin and wage width. -/
structure Floor (z : Island l y) (U : UFrame I) where
  deck : Deck U
  cabin : Cabin
  H : I → ℝ

namespace Floor

variable (k : Floor z U)

abbrev x := steady z k.cabin I
abbrev paid : k.x.Season := .paid k.H

variable (t s w)

abbrev c := k.cabin.seq I
abbrev run := k.x.run t s k.H
abbrev burst := k.x.burst U

end Floor

abbrev width (z : Island l y) : ℝ := z.W


namespace Floor
variable (k : Floor z U) (w)

abbrev epRun := Chief.runEP w k.c k.H (width z)
abbrev flap := fun i => some ((k.x.deck k.deck).tray i)

def epSolar (n : k.x.Pages m) : Radiation (k.epRun w) n :=
  fun d => ⟨fun _ _ => m.toPodium.token d⟩

omit [Serre.Available] [Brew] [Blend] in
lemma epRadiant (n : k.x.Pages m) : Radiant (k.epSolar w n) := by
  intro d _ i X
  refine (congrArg _ (m.toPodium.acts d X)).trans ?_
  rfl

abbrev visit (e : Bool) (n : k.x.Pages m) :=
  Chief.visit w k.c k.H (width z) k.deck z e n k.flap

@[instance_reducible]
def mirror {n : k.x.Pages m}
    (A : Deposit (n.station k.burst f) ((k.epRun w).month n) Q) :
    k.paid.Glass s w.polished n U f Q.Yaw Q.ι where
  duo := A.office.duo
  head := Q.ledger.heading
  orders := (A.edict ((k.x.epYears s w.polished).wharf n k.burst f)).toOrders

end Floor

variable (M : Maze t w z L Q) (k : Floor z U)

section Year
variable (r : k.x.Forms t)

abbrev Earns (v : t.Valid) :=
  M.chief.Earnings s k.c k.H (width z) k.deck v f r

variable (u : (k.run t s).Lit)

abbrev era :=
  M.chief.period s k.c k.H (width z) k.deck f r u

abbrev till :=
  cashier (M.era k r u) M.price (k.x.solar s r k.H)

abbrev cup : k.paid.Vase s r U f Q.Yaw Q.ι :=
  Rise.fill (M.till k r u).deposit

end Year


section Episode
variable (e : Bool) (n : k.x.Pages m)

abbrev Visits :=
  M.chief.VisitEarnings w k.c k.H (width z) k.deck f e n k.flap

variable (u : (k.epRun w).Lit)

abbrev epEra (_ : Maze t w z L Q) (k : Floor z U)
    (e : Bool) (n : k.x.Pages m) (u : (k.epRun w).Lit) :=
  (k.visit w e n).period Flt f L (z.T e) u

abbrev epTill :=
  cashier (M.epEra k e n u) M.price (k.epSolar w n)

abbrev flask : k.paid.Glass s w.polished n U f Q.Yaw Q.ι :=
  k.mirror w (M.epTill k e n u).deposit

end Episode

namespace Key
variable {M k} (h : M.Key)
include h

lemma register {r : k.x.Forms t} (v : t.Valid) (e : M.Earns k r v) :
    (k.run t s).Registered (M.till k r e.lit) (fun _ => S.clock.totalDim) :=
  e.operating.registered h.healthy h.tiler h.paint (k.x.radiant s r k.H)

lemma epRegister {e : Bool} {n : k.x.Pages m} (a : M.Visits k e n) :
    (k.epRun w).Registered (M.epTill k e n a.lit) (fun _ => S.clock.totalDim) :=
  a.operating.registered h.healthy h.tiler (h.ends e) (k.epRadiant w n)
end Key


/-- Static finance charter at the counter. -/
structure Finance (v : t.Valid) : Prop extends M.Key where
  slots : f.slots = Z
  span : 1 ≤ z.W
  islet : Islet z f
  agrees : M.chief.Agrees w v f


abbrev High (k : Floor z U) := k.x.base.High U k.deck k.H

namespace Finance
variable {M k} {v : t.Valid} (h : M.Finance v)
include h

lemma request (a : k.x.Area f k.deck) (high : High k) :
    Chief.Request z Z f k.c k.H (width z) k.deck f := by
  have span := h.span
  constructor
  · exact a.under
  · exact a.covers
  · exact h.slots
  · rw [max_eq_right span]
  all_goals assumption

lemma earns {r : k.x.Forms t} (hr : k.x.Status t f k.deck r) (high : High k) :
    M.Earns k r v :=
  h.agrees.year (h.request hr.toArea high) hr.ok hr.tray

lemma visits {e} {n : k.x.Pages m} (hr : k.x.Area f k.deck)
    (hn : k.x.PageOK m e k.deck n) (high : High k) :
    M.Visits k e n :=
  h.agrees.ep (h.request hr high) hn.ok hn.tray (fun _ => rfl)

end Finance
end Maze
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

end
end

/-!
# Staying in D: concrete season venues

Use `Timbral.DayRights` from the shop and Actual setup. At a Rise,
deck, unary palette:

* require Status and the possibility of getting EP records.
* wider bare guard just takes `∀ i, x.W i ≤ (Cloud.normalize (H i)).val`.
* paid takes a financed maze (one island) and
  uses taller pages: EP records clear for the mist.

This merely fixes the arenas and requirements; activation will
also need qualifications on the ambient/story parameters.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Place Supply PIT
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {hp : m.Polished} {v : t.Valid}


variable {Flt : Fleet B.rates p} {d : Deck U}

namespace Rise

/-- Story in D. -/
structure Stay (x : Rise l y I) (t : Timbral m) (f : Face) (d : Deck U)
    (r : x.Forms t) : Prop extends x.Status t f d r where
  pages (e) : ∃ n, x.PageOK m e d n
  span : ∀ᶠ i in U.f, 1 ≤ x.W₀ i

variable {μ : Mist l y t} {H : I → ℝ}

/-- Taller story. -/
structure Tower (x : Rise l y I) (μ : Mist l y t) (f : Face) (d : Deck U)
    (r : x.Forms t) (H : I → ℝ) : Prop extends x.Status t f d r, x.Tall μ f d r H where
  span : ∀ᶠ i in U.f, 1 ≤ x.W₀ i

omit [QLinear B.N] in
lemma Tower.stay (h : x.Tower μ f d r H) : x.Stay t f d r where
  toStatus := h.toStatus
  span := h.span
  pages e := (h.pages e).imp fun _ c => c.toPageOK

variable [JacketKit]


namespace Stay
variable (h : x.Stay t f d r) (c : t.DayRights s l y Flt)

/-- Bare arena at any guard width (for usage require `∀ i, x.W i ≤ (Cloud.normalize (H i)).val`). -/
@[instance_reducible]
def bare (H : I → ℝ) : Arena x t s U f Idle f where
  v := c.amber.valid
  hp := c.mood.polished
  deck := d
  r := r
  rd := h.rawD s c.mood.charter
  j := .bare
  H := H
  vase := x.mug s r U f
  seen e := x.PageOK m e d
  raw seen := h.rawEp seen s c.mood.charter c.mood.polished
  glass _ := x.jug s c.mood.polished _ U f

theorem bare_ground (le : ∀ i, x.W i ≤ (Cloud.normalize (H i)).val) : (h.bare c H).Ground where
  status := h.toStatus
  span := h.span
  width _ := le_rfl
  paper := le
  pages := h.pages
  ok := id
  head _ := rfl

abbrev thin := h.bare c x.W₀

end Stay
end Rise

open Wall

namespace Maze

variable {z : Island l y} {Z : Finset ℕ} {σ : Type}
variable {L : Legend l y Z σ}
variable {R : Roster} {K : Wall.Shape R} {Q : Counter K f}
variable {μ : Mist l y t}
variable [JacketKit]


variable {w : m.Warranty s l Flt}

abbrev Floor.Tower (k : Floor z U) (μ : Mist l y t) (f : Face) (r : k.x.Forms t) :=
  k.x.Tower μ f k.deck r k.H

namespace Finance

variable {M : Maze t w z L Q} (pays : M.Finance v)
variable (k : Floor z U) {r : k.x.Forms t} (h : k.Tower μ f r)

/-- Arena at this maze. -/
@[instance_reducible]
def paid : Arena k.x t s U f Q.Yaw Q.ι where
  v := v
  hp := w.polished
  deck := k.deck
  r := r
  rd := h.rawD s w.charter
  j := k.paid
  H := k.H
  vase := M.cup k r (pays.earns h.toStatus h.high).lit
  seen := k.x.Clear μ f k.deck r k.H
  raw c := h.rawEp c.toPageOK s w.charter w.polished
  glass {e n} c := M.flask k e n (pays.visits h.toArea c.toPageOK h.high).lit

lemma paid_ground : (pays.paid k h).Ground where
  status := h.toStatus
  span := h.span
  width i := by
    change k.x.W i ≤ (Cloud.normalize (k.H i)).val
    rw [Cloud.normalize_pos ((k.x.base.width_pos i).trans_le (h.high.tall i))]
    exact h.high.tall i
  paper _ := le_rfl
  pages := h.pages
  ok a := a.toPageOK
  head _ := rfl

end Finance
end Maze


variable [JacketKit]

/-- Arena cases for a given ambient mist and day rights. -/
inductive Story (μ : Mist l y t) (c : t.DayRights s l y Flt) :
    {x : Rise l y I} → {D ι : Type} → [AddCommGroup D] → [Module ℚ D] →
      Arena x t s U f D ι → Prop
  | bare {x : Rise l y I} {d} {r : x.Forms t} (h : x.Stay t f (U:=U) d r)
      (H) (le : ∀ i, x.W i ≤ (Cloud.normalize (H i)).val) :
      Story μ c (h.bare c H)
  | paid {z : Island l y} {R : Roster} {K : Wall.Shape R} {Q : Counter K f}
      {Z : Finset ℕ} {σ : Type} {L : Legend l y Z σ}
      (M : Maze t c.mood z L Q) (pays : M.Finance c.amber.valid)
      (k : Maze.Floor z U) {r} (h : k.Tower μ f r) :
      Story μ c (pays.paid k h)

variable [AddCommGroup D] [Module ℚ D] {μ : Mist l y t}
variable {c : t.DayRights s l y Flt} {a : Arena x t s U f D ι}

namespace Story

lemma ground (run : Story μ c a) : a.Ground := by
  cases run with
  | bare h H le => exact h.bare_ground c le
  | paid _ p k h => exact p.paid_ground k h

end Story

/-- The cases of `Story` of interest for the main clearance.
A wide bare arena is used only as companion to an actual paid arena.
In particular this gives access to wage-width estimates. -/
inductive Tale (μ : Mist l y t) (c : t.DayRights s l y Flt) :
    {x : Rise l y I} → {D ι : Type} → [AddCommGroup D] → [Module ℚ D] →
      Arena x t s U f D ι → Prop
  | thin {x : Rise l y I} {d} {r : x.Forms t} (h : x.Stay t f (U:=U) d r) :
      Tale μ c (h.thin c)
  | paid {z : Island l y} {R : Roster} {K : Wall.Shape R} {Q : Counter K f}
      {Z : Finset ℕ} {σ : Type} {L : Legend l y Z σ}
      (M : Maze t c.mood z L Q) (pays : M.Finance c.amber.valid)
      (k : Maze.Floor z U) {r} (h : k.Tower μ f r) :
      Tale μ c (pays.paid k h)
  | wide {z : Island l y} {R : Roster} {K : Wall.Shape R} {Q : Counter K f}
      {Z : Finset ℕ} {σ : Type} {L : Legend l y Z σ}
      (M : Maze t c.mood z L Q) (pays : M.Finance c.amber.valid)
      (k : Maze.Floor z U) {r} (h : k.Tower μ f r) :
      Tale μ c (h.stay.bare c k.H)

lemma Tale.story (run : Tale μ c a) : Story μ c a := by
  cases run with
  | thin h => exact .bare h _ fun _ => le_rfl
  | paid M p k h => exact .paid M p k h
  | wide _ p k h => exact .bare h.stay _ (p.paid_ground k h).width

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
