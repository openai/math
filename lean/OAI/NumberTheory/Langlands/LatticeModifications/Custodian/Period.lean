module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Coupon
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Printing

/-!
# Unary period

One deck, one booklet, no aperture, era at the deck epoch.
Exchange prices at **all** valid fees. Many of the exported
properties go beyond annual economics; in particular, the era
layer is fully exposed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Filter PIT Supply
open scoped Ac Topology
open Pillar (Orchard Annual Cash addC Button)

variable {I : Type} {M : Machine I} {p : Lamps M} {σ : Type}

/-- Period data. -/
structure Period (s : Station I) (h : Holders p) (O : Orchard σ) where
  lit (i : I) : (p i).Lit
  D : Deck s.U
  c : I → Vacuum.RateCard
  b : Books h.gears
  booklet : Booklet h b O.S
  W : ℝ
  paint : (s.F → ℝ) →ₗ[ℝ] (σ → ℝ)

namespace Period
variable {s : Station I} {h : Holders p} {O : Orchard σ} (q : Period s h O)

abbrev year (t : I) := q.D.epoch.inn t
abbrev wallet (t : I) := q.booklet.wallet (q.year t)

def pigment (α : Badges) : σ → ℝ := q.paint (s.here α.width)

abbrev ok (t : I) := payOK s.F (q.D.tray t)
abbrev lag (t : I) := lags (q.D.tray t)

def panel (a : O.Fee) : h.Panel :=
  q.booklet.pin q.year (fun _ => a)

def coin (A : I → Tokens) : Cash s.U where
  unit i := (q.booklet.page (A i).pay i).stall.width * (q.booklet.page (A i).pay i).stall.unit
  pos := .of_forall fun i => mul_pos
    (q.booklet.page (A i).pay i).stall.width_pos
    (q.booklet.page (A i).pay i).stall.unit_pos

def calendar : Calendar s h O Unit O.S I I where
  shape := q.paint.toAddMonoidHom.comp (AddMonoidHom.fst ..)
  active _ := True
  panel _ := q.panel
  W := q.W
  lit := q.lit
  candle i := (p i).factor
  pos i := (p i).pos
  u := s.U
  v := q.year
  when_ _ := id
  area _ := 1
  fee _ a _ := a
  books _ := q.b
  wallet := q.wallet
  tag A t := (A t).pay
  coin := q.coin

abbrev annual : Annual s p O Unit := q.calendar.annual
abbrev z := q.annual.z 0

/-- Local desiderata. -/
structure Good : Prop where
  sound : O.Sound
  debit : ¬O.credit
  free : O.Free
  sleeve : ∀ᶠ i in s.U.f, Sleeve (h i)
  printing : Printing s q.D q.c q.b
  imprint : q.booklet.Imprint s q.D q.c q.W
  extensive {x u} : s.F.White x → s.here x ≤ u → O.wide (q.paint u)
  trusted : ∃ d : ℝ → ℝ, ∀ᶠ t in s.U.f,
    (q.wallet t).Trusted O (holders h) d q.pigment (q.ok t) (q.lag t)

/-- Eligible, with converging widths. -/
structure Steady (s : Station I) (A : I → Tokens) : Prop extends PlainPage s A where
  attained : s.Attained (fun i => (A i).width) (s.temper (fun i => (A i).width))

structure Joint (A B C : I → Tokens) : Prop where
  left : PlainPage s A
  right : PlainPage s B
  product : PlainPage s C
  cat : ∀ᶠ i in s.U.f, CatWords (A i) (B i) (C i)
  lag : ∀ᶠ i in s.U.f, q.lag i (B i).pay (A i).pay

/-- Lamp scalar corresponding to price shift. -/
def scalar (t : ℝ) : Scalars p :=
  fun i => (h i).alpha ((h i).width * (t / q.W))

/-- Tight shift in a post. -/
def Mirrors (A : I → Tokens) (m : I → Marker) : Prop :=
  ∀ a, O.Valid a → ∀ t, 0 ≤ t →
    let P := q.annual.plate 0 a
    let Q := q.annual.plate 0 (addC a t)
    q.annual.Goes A m (P.push (q.scalar t)) Q ∧
    q.annual.Goes A m Q (P.push (q.scalar t)) ∧
    q.annual.Goes A m (Q.pull (q.scalar t)) P

/-- Earning certificate in a given era, at given widths. -/
def Tally (t : I) (α β γ : Badges) (b : O.Fee) (w : Move (q.b.v β)) : Prop :=
  let l := q.wallet t α
  let r := q.wallet t γ
  let f := q.b.mul α β γ
  (q.wallet t β).crate.Room b →
  ∀ a, O.Valid a → l.crate.Room a → ∀ E, l.Full a E →
    (r.crate.Room (a+b) → ∀ G, r.Full (a+b) G →
      l.money.pays (Earn f w E G) 0) ∧
    ∀ d : ℝ, 0 < d → r.crate.Room (addC (a+b) d) →
      ∀ G, r.Full (addC (a+b) d) G →
        l.money.min (d * O.gross (q.pigment α)) (Earn f w E G)

/-- Era hero. The width of this word needn't converge. -/
def Income (B : I → Tokens) (b : O.Fee) (x : Button M B) : Prop :=
  ∀ᶠ t in s.U.f, let β := (B t).pay
    ∃ w : Move (q.b.v β),
      (∀ᶠ i in (q.year t).f,
        Sync (Spigot (N := M.N i)) (x i) (w i) ∧
          (h i).c.rank (w i).carrier = 1) ∧
      ∀ α γ, q.ok t α → q.ok t γ → CatWords α β γ → q.lag t β α →
        q.Tally t α β γ b w

abbrev Coupon (B : I → Tokens) := q.calendar.Coupon 0 B

def Repaid (B : I → Tokens) (b : O.Fee) (x : Button M B) :=
  q.annual.Earns x 0 b ∧ q.annual.Detects x 0 b

/-- Consequences of `Good`. -/
structure Sound : Prop where
  reliable : q.calendar.Reliable
  bid {A} : PlainPage s A → q.calendar.Bid 0 A
  matched {A B C} : q.Joint A B C →
    q.calendar.Matched 0 A 0 B C ∧ Par (q.coin A) (q.coin C)
  heat {A B C a} : q.Joint A B C → Steady s A → Steady s B → O.Valid a →
    q.calendar.Flame 0 A 0 B C a
  cost {A a} : Steady s A → O.Live (q.z A) a →
    (q.coin A).pays (fun i => gap ⊤ ((q.panel a).on A i)) (O.pay (q.z A) a)
  valid : q.annual.Valid
  whole : q.annual.Whole
  promotes : q.annual.Promotes
  mirror {A m} : q.annual.Post 0 A m → q.Mirrors A m
  pay {A m a} : q.annual.Post 0 A m → O.Live (q.z A) a →
    (q.annual.cash m).pays (fun i => gap ⊤ (q.annual.shelf 0 A a i)) (O.pay (q.z A) a)
  repaid {B b x} : PlainPage s B → O.Valid b → q.Income B b x → q.Repaid B b x
  license {B b x} : Steady s B → O.Live (q.z B) b → q.Coupon B b x →
    q.annual.License x O.native 0 (q.z B) b

end Period

class PeriodKit : Prop where
  sound {I : Type} {M : Machine I} {p : Lamps M} {σ : Type}
    {s : Station I} {h : Holders p} {O : Orchard σ}
    {q : Period s h O} : q.Good → q.Sound

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
