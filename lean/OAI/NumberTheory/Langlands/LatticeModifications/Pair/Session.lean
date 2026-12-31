module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.QuantAPI

/-!
# Pairing in a session

A session fixes two stations with a common bank and a refining
sequence of paired masks of increasing accuracy. We pair real
charges presented as scaled differences of powered ones.

For applications the main property of a paired value is that either
charge can be read by programs in the **other** variable, chosen
independently of this charge (though they can depend on all the mask
data). This gives e.g. linearity directly, without having to specify
any coherent presentations by powered charges.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac
open Filter Topology

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
variable {b c : Base S} {s t : Format} {x : Station b s} {y : Station c t}

/-- A charge quoted at a cost scale `K`. The actual unnormalized
sum-of-absolute-coefficients cost would be `2*K`. -/
def Quotes (bank : Bank S) (x : Station b s) (χ : b.cat → ℝ) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∃ a b, Powered bank x a ∧ Powered bank x b ∧
    ∀ X, χ X = K * (a X - b X)

structure Session (x : Station b s) (y : Station c t) where
  bank : Bank S
  pad : ℕ → Pad x y
  err : ℕ → ℝ

namespace Session

variable (g : Session x y)

def swap : Session y x := ⟨g.bank, fun n => (g.pad n).swap, g.err⟩

def Copies : Prop :=
  ∀ m n, m ≤ n → (g.pad m).Copies (g.pad n) (g.err m + g.err n)


structure Good : Prop where
  left : x.Good
  right : y.Good
  ok : ∀ n, (g.pad n).Ok g.bank (g.err n)
  zero : Tendsto g.err atTop (𝓝 0)
  copies : g.Copies
  copies' : g.swap.Copies

end Session

/-- A sound run. -/
structure Voice (y : Station c t) where
  charge : c.cat → ℝ
  run : Run y
  sound : run.Sound charge

structure Chord (y : Station c t) where
  plus : Voice y
  minus : Voice y

def Voice.low (q : Voice y) {a : S}
    (x : Station b s) (u : Request b (y.box ⊗ₒ a)) : b.cat :=
  Pair.low x.price (u.play q.run.p q.sound.battery)

namespace Chord

variable (q : Chord y)

/-- Voices track the masks and are used to price a given charge. -/
structure Valid (g : Session y x) (ψ : c.cat → ℝ) (L : ℝ) : Prop where
  plus : ∀ n, (g.pad n).Tracks q.plus.run (g.err n)
  minus : ∀ n, (g.pad n).Tracks q.minus.run (g.err n)
  nonneg : 0 ≤ L
  price : ∀ X, ψ X = L * (q.plus.charge X - q.minus.charge X)

/-- Listening: apply `χ` to the two low objects, subtract and scale. -/
def sample (x : Station b s) (L : ℝ) {a : S} (u : Request b (y.box ⊗ₒ a))
    (χ : b.cat → ℝ) : ℝ :=
  L * (χ (q.plus.low x u) - χ (q.minus.low x u))

end Chord


namespace Pad

variable (d : Pad x y)

/-- Raw two-chord readout in both slots. -/
def bracket (K L : ℝ) (p : Chord x) (q : Chord y) : ℝ :=
  L * (K * (d.read p.plus.run q.plus.run - d.read p.minus.run q.plus.run) -
    K * (d.read p.plus.run q.minus.run - d.read p.minus.run q.minus.run))

end Pad

namespace Session

variable (g : Session x y)

/-- A limit of raw readouts at some quoted scales. -/
def Result (χ : b.cat → ℝ) (ψ : c.cat → ℝ) (r : ℝ) : Prop :=
  ∃ K L, ∃ p : Chord x, ∃ q : Chord y,
    p.Valid g χ K ∧ q.Valid g.swap ψ L ∧
    Tendsto (fun n => (g.pad n).bracket K L p q) atTop (𝓝 r)

open Classical in
/-- Paired value (on good data). -/
def pair (χ : b.cat → ℝ) (ψ : c.cat → ℝ) : ℝ :=
  if h : ∃ r, g.Result χ ψ r then h.choose else 0

end Session

namespace Run

/-- Requesting programs for multiple uses at once. -/
def Ready (p : Run x) (bank : Bank S) (asks : Set (Ask bank x.box)) : Prop :=
  ∀ a ∈ asks, p.score a.mask ≤ 2 * a.error

end Run


lemma Quotes.chord {bank : Bank S} {ψ : c.cat → ℝ} {L : ℝ} (h : Quotes bank y ψ L)
    (asks : Set (Ask bank y.box)) (hs : asks.Countable) :
    ∃ q : Chord y, q.plus.run.Ready bank asks ∧ q.minus.run.Ready bank asks ∧
      ∀ X, ψ X = L * (q.plus.charge X - q.minus.charge X) := by
  obtain ⟨_, a, d, ha, hd, eq⟩ := h
  obtain ⟨p, hp, hp'⟩ := ha asks hs
  obtain ⟨m, hm, hm'⟩ := hd asks hs
  exact ⟨⟨⟨a,p,hp⟩, ⟨d,m,hm⟩⟩, hp', hm', eq⟩

namespace Session.Good

variable {g : Session x y}

lemma nonneg (h : g.Good) (n) : 0 ≤ g.err n := (h.ok n).nonneg

lemma requests (h : g.Good) (n) :
    ∃ u : (g.pad n).Req, (g.pad n).Partial u (g.err n) :=
  (h.ok n).left _

/-- Countable reserving criterion. -/
lemma reserve (h : g.Good) :
    ∃ s : Set (Ask g.bank x.box), s.Countable ∧
      ∀ p : Run x, p.Ready g.bank s → ∀ n, (g.pad n).Tracks p (g.err n) := by
  have := h.right.projects.ok.finite
  choose e le bank using fun n => (h.ok n).credit
  let f (nj : ℕ × t.Label) : Ask g.bank x.box :=
    ⟨_, _, _, bank nj.1 nj.2⟩
  refine ⟨Set.range f, Set.countable_range f, ?_⟩
  intro p hp n j
  exact (hp (f (n,j)) ⟨_,rfl⟩).trans (by gcongr; exact le n j)


lemma chord {χ : b.cat → ℝ} {K : ℝ} (h : g.Good) (quote : Quotes g.bank x χ K) :
    ∃ p : Chord x, p.Valid g χ K := by
  obtain ⟨s, sc, hs⟩ := h.reserve
  obtain ⟨q, qa, qb, eq⟩ := quote.chord s sc
  exact ⟨q, ⟨hs _ qa, hs _ qb, quote.1, eq⟩⟩

end Session.Good

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
