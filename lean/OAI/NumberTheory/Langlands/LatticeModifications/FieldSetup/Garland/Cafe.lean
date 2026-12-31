module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Calendar
public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Viable

/-!
# Metering with unary sockets

Garland.TransferAPI below.

Choose a garland (pricing palette). This gives a score on songs.
After specifying a wage range (L), we give a fixed price and
precision guard (K). For each forecast, we can issue leases in
the sense of YearlyPies.

A request at season v and stock w uses a list of orders.
Each order has

* command (dose, aimed song, tax);
* wage amounts y on sockets;
* optional portion on sockets (normally all ones).

Effective exposures are per dose, for wage amounts
multiplied by portions. Score also weighted by portions,
as given by `partialScore`; if portions are one, just the
song score. Charge the stock this wage amount times dose;
thus any multiple of y fitting in the socket capacities
(with relative margin) is feasible.

Optionally use tinted banks; must then focus on an order aiming
for a viable non-terminal song and using all portions, with
appreciable dose. All tinted banks are drawn from one socket.

The lease gives a rig and guarantees price tests, as well as
repelling on terminal readings. Readings are at plates in
weather conditions on a film that shines. Given bid multiplier t,
read each order with some song at prices within guard (K times price
up to t times tax), with receipts on all plates (regardless of
portion) up to K times bid-adjusted tax. Return total of fares
(exposure-weighted price and drop in score taxed at adjusted rate)
times dose.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Garland

open Pie Marks Engine Rates EN

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p}
    {a : S.QuakeShape} {ss : Finset Bool} {ι : Type}
    (G : Garland a ss ι)

structure Chart [Fintype ι] (b : ℕ) extends G.marks.Ranking b where
  part : G.marks.Song b → G.Socket → ℝ
  sum (s) : ∑ k, part s k = score s

structure Order (b : ℕ) extends G.marks.Command b where
  y : G.Socket → ℝ
  portion : G.Socket → ℝ := fun _ => 1

variable {G} {b : ℕ}

namespace Order

structure Regular (o : G.Order b) (L B : ℝ) : Prop extends o.toCommand.Regular B where
  wage (k) : o.y k ∈ Set.Icc L⁻¹ L
  portion (k) : o.portion k ∈ Set.Icc (0:ℝ) 1

structure Focus (o : G.Order b) (B : ℝ) : Prop where
  dose : B⁻¹ ≤ o.dose
  full : o.portion = 1
  viable (x) : (o.aim x).Viable
  nonterminal : ¬∀ x, (o.aim x).Terminal

def use (o : G.Order b) : G.Socket → ℝ :=
  o.portion * o.y

end Order

variable [Fintype ι]

def Chart.partialScore (f : G.Chart b) (portion : G.Socket → ℝ)
    (s : G.marks.Song b) : ℝ :=
  tally (f.part s) portion

lemma Chart.partialScore_one (f : G.Chart b) :
    f.partialScore 1 = f.score := by
  funext s; simp [partialScore, tally_apply, f.sum]

def Order.bill (o : G.Order b) (p : Nat.Primes)
    (f : G.Chart b) (t : ℝ) (i : G.marks.Invoice b) :=
  o.dose * o.toCommand.fare (f.partialScore o.portion)
    (G.hope p o.use) t i


variable {m : Micro} {w : Stock m} {J : Type} [Fintype J]

omit [Fintype ι] in
structure Request (v : PieSeason) (L : ℝ) (tag : w.Leaf → ι)
    (o : J → G.Order b)
    (C : Type) [Fintype C] (dose : ℝ) : Prop where
  few : Fintype.card w.Leaf ≤ m.lg ^ 10
  regular (j) : (o j).Regular L v.B
  sum : ∑ j, (o j).dose ≤ v.B
  capacity (k) :
    (1+v.B⁻¹) * ∑ j, (o j).dose * (o j).use k ≤ capacity S.clock tag k.1
  count : Fintype.card C ≤ v.B
  focus [Nonempty C] : ∃ j, (o j).Focus v.B ∧ (o j).dose = dose

variable {C : Type} [Fintype C] [DecidableEq C]

/-- A total wage supported by invoices. -/
def Read (f : G.Chart b) (D : ℕ) (K : ℝ)
    (v : PieSeason) (o : J → G.Order b)
    (u : ℝ) (X : G.Plates l) (exact : Bool) (z : ℝ) : Prop :=
  ∃ t ∈ Set.Icc 1 v.B, ∃ i : J → G.marks.Invoice b,
    (exact = true → t = 1 ∧ ∀ j, (i j).song = (o j).aim) ∧
    (∀ j, (i j).Small K (t * (o j).tax)) ∧
    (∀ j d, G.marks.Receives D _ (X d)
      (u * (K * (t * (o j).tax))) (i j).song ((i j).cost u)) ∧
    z = ∑ j, (o j).bill p f t (i j)

/-- Terminal reading. -/
def Silent (b D : ℕ) (s u : ℝ) (X : G.Plates l) : Prop :=
  ∃ sig : G.marks.Song b, (∀ x, (sig x).Terminal) ∧
    ∀ d, G.marks.Receives D _ (X d) (cap s ^ 3 * u) sig 0


structure Tint (tag : w.Leaf → ι)
    (p : Nat.Primes) (b D : ℕ) (K dose : ℝ)
    (r : Rig S.clock w C) : Prop where
  single [Nonempty C] :
    ∃ d : Dock S.clock ι, ∀ j, r.group j ≠ none → r.dock tag j = d
  color (j) (h : r.group j ≠ none) :
    (r.hire.recut j).val ≤ 1 + Real.log ((p.val:ℝ)^D) ∧ r.level j ≤ 1
  other (j) (h : r.group j = none) : 2 ≤ r.level j
  mass (i) : dose / (K * Fintype.card C) ≤ r.mass i
  fraction (i) : r.mass i ≤ (2*b+1:ℝ) * r.tipMass i

def Blocks (s u : ℝ) (r : Rig S.clock w C)
    (P : r.R.Plan r.g) (W : r.R.Swatches S.chassis) (y : r.R.Film S.chassis p) : Prop :=
  ∀ {K : LabelKit} {A : RateAtlas K} {G : Geo K} (t : Tuner)
    (Q : Choir A G p),
  (∀ k, Real.log (Nat.card (Ink.label t (S.Idx k) s)) ≤ s ^ (1.5:ℝ)) →
  let setup := r.setup A t S.chassis s
  setup.MimeLaw Q →
  ∀ i H a, H ≤ cap s * u → a ≤ r.mass i * s ^ (-1.8:ℝ) →
  setup.Repels Q u H P W i (setup.echo Q y (some i)) a


structure Lease (l : S.Scope p) (f : G.Chart b) (D : ℕ) (K : ℝ) (F₀ : S.Metar)
    (v : PieSeason) (tag : w.Leaf → ι) (o : J → G.Order b) (dose : ℝ)
    (r : Rig S.clock w C) : Prop where
  layout : v.Layout r
  tint : Tint tag p b D K dose r
  plan (u) (hu : u ∈ Set.Ioc 0 v.u0) :
    ∃ (P : r.R.Plan r.g) (W : r.R.Swatches S.chassis), P.Fits r.level v.s u ∧
      ∀ (X : G.Plates l), Mild X F₀ v.s u →
      ∀ y, Lit X v u tag r y →
        v.Helps u r P W y (Read f D K v o u X) ∧
        (Silent b D v.s u X → Blocks v.s u r P W y)

/-- Lease service in season. -/
def Issues (l : S.Scope p) (f : G.Chart b) (D : ℕ) (L K : ℝ) (F₀ : S.Metar)
    (v : PieSeason) (m : Micro) : Prop :=
  ∀ {w : Stock m} (tag : w.Leaf → ι)
    {J : Type} [Fintype J] (o : J → G.Order b)
    (C : Type) [Fintype C] [DecidableEq C] (dose),
    Request v L tag o C dose → ∃ r : Rig S.clock w C, Lease l f D K F₀ v tag o dose r


class TransferAPI : Prop where
  yearly :
    ∀ {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
      {p : Nat.Primes} {l : S.Scope p} {b D}, l.MeterSize b D →
    ∀ {a : S.QuakeShape} {ss} {ι : Type} [Fintype ι]
      {G : Garland a ss ι}, G.Good p →
    ∃ f : G.Chart b, ∀ L ≥ 1, ∃ K ≥ 1, ∀ F₀, YearlyPies (Issues l f D L K F₀)

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Garland
