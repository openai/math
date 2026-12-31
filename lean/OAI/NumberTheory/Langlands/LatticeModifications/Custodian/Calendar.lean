module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Sleeve
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Annual
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register.Griddle

/-!
# Calendars: years assembled from eras

* A station indexes years.
* A date indexes a whole era. Data on a year need not determine the date.
* Each era has a wallet in its own currency and a translation of fees.
* An annual currency includes a factor of area compared with
  the era currency. The Candle (factor of the annual lamp)
  may differ from the Holder lamp.

Economic desiderata for assembling Annual data are in the following files.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Filter PIT Supply
open scoped Ac
open Pillar (Orchard Annual Cash addC)


variable {I : Type} {M : Machine I} {p : Lamps M} {h : Holders p}

section Slice
variable {J : Type}

abbrev sliceMachine (M : Machine I) (f : J → I) : Machine J where
  bench j := M.bench (f j)
  R j := M.R (f j)
  Mask j := M.Mask (f j)
  finite j := M.finite (f j)

abbrev sliceLamps (p : Lamps M) (f : J → I) : Lamps (sliceMachine M f) :=
  fun j => p (f j)

abbrev slice (h : Holders p) (f : J → I) : Holders (sliceLamps p f) :=
  fun j => h (f j)

end Slice

/-- Total cover; in particular, singleton cover = inequality. -/
def FaceCover {S : Type*} {n : ℕ} (a : Fin n → S → ℝ) (b : S → ℝ) : Prop :=
  ∀ x, ∃ j, b x ≤ a j x

abbrev torches (p : Lamps M) (r : I → ℝ) (hr : ∀ i, 0 < r i) : Lamps M :=
  fun i => {p i with factor := r i, pos := hr i}

variable {σ : Type}

/-- A calendar. Aperture group H, eras indexed by T each using J. -/
structure Calendar (s : Station I) (h : Holders p) (O : Orchard σ)
    (H : Type) [AddCommGroup H] (S : Type*) (T J : Type) where
  shape : ((s.F → ℝ) × H) →+ (σ → ℝ)
  active : H → Prop
  panel : H → O.Fee → h.Panel
  W : ℝ
  lit (i : I) : (p i).Lit
  candle : I → ℝ
  pos (i) : 0 < candle i
  u : UFrame T
  v : T → UFrame J
  when_ : T → J → I
  area : T → ℝ
  fee : H → O.Fee → T → S → ℝ
  books (t : T) : Books (slice h (when_ t)).gears
  wallet (t : T) : Wallet (v t) (slice h (when_ t)).gears S (books t)
  tag : (I → Tokens) → T → Badges
  coin : (I → Tokens) → Cash s.U

namespace Calendar
variable {s : Station I} {O : Orchard σ} {H : Type} [AddCommGroup H]
  {S : Type*} {T J : Type}
variable (q : Calendar s h O H S T J)

abbrev lamps := torches p q.candle q.pos

abbrev annual : Annual s q.lamps O H where
  shape := q.shape
  active := q.active
  plate k a := (q.panel k a).screen
  W := q.W
  rate := q.W⁻¹
  lit i := by
    obtain ⟨a,b,c,d,e⟩ := q.lit i
    exact ⟨a,b,c,d,e⟩

abbrev z := q.annual.z

abbrev gears (t : T) := (slice h (q.when_ t)).gears

abbrev shelves (t : T) := holders (slice h (q.when_ t))

abbrev reg (A : I → Tokens) (t : T) := q.wallet t (q.tag A t)

abbrev mul (A B C : I → Tokens) (t : T) :=
  (q.books t).mul (q.tag A t) (q.tag B t) (q.tag C t)

/-- Global desiderata. -/
structure Setup : Prop where
  sound : O.Sound
  window : 0 < q.W
  area : ∀ᶠ t in q.u.f, 0 < q.area t
  year {P : I → Prop} :
    (∀ᶠ i in s.U.f, P i) ↔ ∀ᶠ t in q.u.f, ∀ᶠ j in (q.v t).f, P (q.when_ t j)
  sleeve : ∀ᶠ i in s.U.f, Sleeve (h i)

/-- Coin values are gear currency times area.
Stonewalls the cut (which need not determine the aperture). -/
def InTune (A : I → Tokens) (t : T) : Prop :=
  ∀ᶠ j in (q.v t).f,
    (q.coin A).unit (q.when_ t j) = (q.reg A t).money.unit j * q.area t

/-- Pledging at a mark: Coin cost matches the annual currency. -/
def Pledged (A : I → Tokens) (m : I → Marker) : Prop :=
  ∀ᶠ i in s.U.f,
    (q.coin A).unit i = s.unit m i * ((h i).width / q.W) * ((p i).factor / q.candle i)

section
variable (k : H) (A : I → Tokens)

/-- Transfer: year shelf on the token read at the tag. -/
def Shows (a : O.Fee) (t : T) (E : Epic.Plate (q.gears t) ((q.books t).v (q.tag A t))) :
    Prop :=
  ∀ᶠ j in (q.v t).f,
    Sync (q.gears t j).c.Cut ((q.panel k a).on A (q.when_ t j)) (E j)

/-- Era desiderata at a token-word and aperture. -/
structure Bid : Prop where
  reads : ∀ᶠ t in q.u.f,
    Reads (q.books t) (q.v t) (fun j => A (q.when_ t j)) (q.tag A t)
  tune : ∀ᶠ t in q.u.f, q.InTune A t
  fiscal : ∀ᶠ t in q.u.f, ∃ x, (q.reg A t).Fiscal x
  width : ∀ᶠ t in q.u.f, ∀ᶠ j in (q.v t).f,
    ((q.reg A t).acct j).stall.width * q.W = (h (q.when_ t j)).width
  deep : ∀ᶠ t in q.u.f, (q.reg A t).crate.Deep q.W
  room (a) : O.Valid a →
    ∀ᶠ t in q.u.f, (q.reg A t).crate.Room (q.fee k a t) ∧
      (q.reg A t).crate.Room (addC (q.fee k a t) q.W)
  sal (a) : O.Valid a → ∀ᶠ i in s.U.f, (h i).sal ((q.panel k a).on A i)
  full (a) : O.Valid a → ∀ᶠ t in q.u.f, ∃ E, q.Shows k A a t E ∧
    (q.reg A t).Full (q.fee k a t) E
  shift (a) : O.Valid a →
    ∀ᶠ t in q.u.f, q.fee k (addC a q.W) t ≤ addC (q.fee k a t) q.W
  cover {n : ℕ} : 0 < n →
    ∀ (a : Fin n → O.Fee) (b), (∀ i, O.Valid (a i)) → O.Valid b → FaceCover a b →
      ∀ᶠ t in q.u.f, FaceCover (fun i => q.fee k (a i) t) (q.fee k b t)

open scoped Topology

def gain (a b : O.Fee) (t : T) :=
  (q.reg A t).gain (q.fee k a t) (q.fee k b t)

def Charged : Prop :=
  ∀ a, O.Live (q.z k A) a → ∀ w : ℝ, 0 < w →
    Tendsto (fun t => q.gain k A a (addC a w) t / q.area t) q.u.f
      (𝓝 (w * O.gross (q.z k A)))

def Dribble : Prop :=
  ∀ a b r, O.Valid a → O.Valid b → a ≤ b →
    (∀ᶠ y in 𝓝 (q.z k A), O.leak y a b r) →
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ t in q.u.f, q.gain k A a b t ≤ (r+ε) * q.area t

end

/-- Two bids working together.
Cash-parity of context and product follows when pledged at the same mark. -/
structure Matched (k : H) (A : I → Tokens) (j : H) (B C : I → Tokens) : Prop where
  reads : ∀ᶠ t in q.u.f,
    ReadsMul (q.books t) (q.v t) (A ∘ q.when_ t) (B ∘ q.when_ t) (C ∘ q.when_ t)
      (q.tag A t) (q.tag B t) (q.tag C t)
  blend : ∀ᶠ t in q.u.f, ∃ proto,
    (q.reg A t).Blend (q.reg B t) (q.reg C t) (q.mul A B C t) proto
  add (a b) : O.Valid a → O.Valid b →
    ∀ᶠ t in q.u.f, q.fee (k+j) (a+b) t = q.fee k a t + q.fee j b t

/-- Economic assumptions for validity of the Annual. -/
structure Reliable : Prop extends q.Setup where
  post {k A m} : q.annual.Post k A m →
    q.Bid k A ∧ q.Pledged A m ∧ q.Charged k A ∧ q.Dribble k A
  matched {k j A m B n C} :
    q.annual.Post k A m → q.annual.Post j B n → q.annual.Post (k+j) C m →
    Annual.Later s A B C m → q.Matched k A j B C

end Calendar

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
