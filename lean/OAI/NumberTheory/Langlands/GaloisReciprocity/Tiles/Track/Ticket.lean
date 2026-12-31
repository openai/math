module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Ray
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track.Arena
public import OAI.ArithmeticGeometry.Langlands.Pack.Transfer

/-!
# A scalar test request

For the three transfers. Interval of comparison gaps of scale
Δ; frame locations in absolute time ≤ span. Usually testing
the carrier of the box, at Corner instead testing a short set
placed very near zero (which saves the O(T) load).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands ArithmeticGeometry.Langlands
open Logic.Langlands.Pulse Real
open scoped Pointwise

def stride (T : ℝ) := Pack.cutoff T / 8
def stops (T : ℝ) : Stops := ⟨exp (stride T / 8),1/10⟩

/-- Bonus alphabet used for the probe. -/
structure Bonus where
  V : Alphabet
  u : V → ℝ
  set : Set ℝ

structure Bonus.Good (B : Bonus) (m err : ℝ) : Prop where
  inj : Function.Injective B.u
  mem (v) : B.u v ∈ B.set
  bound (v) : |B.u v| ≤ 1
  size : log (Nat.card B.V) ≤ m + err
  double : ∃ f : Finset ℝ, B.set + B.set ⊆ (f:Set ℝ) ∧
    (f.card : ℝ) ≤ exp (2*err) * Nat.card B.V

structure Ticket where
  T : ℝ
  span : ℝ
  W : Pack.Box ℝ
  cost : ℝ
  p : Nat.Primes
  j : ℕ
  bonus : Bonus

namespace Ticket
variable (t : Ticket) (M : Mission) (d : ℕ)

abbrev m := t.W.m
abbrev prec := 4*t.m
abbrev Δ := stride t.T
abbrev D := t.bonus.set

def shot : Shot := ⟨t.p,t.j,.low⟩

def arena : Arena where
  toStops := stops t.T
  z := delay t.shot
  span := t.span
  near p := M.good p ∧ Pack.Near t.W t.cost (M.value d p 1)
  small p := M.good p ∧ t.W.Small t.prec t.cost (M.value d p 1) t.D

abbrev z := delay t.shot

def bill (d : ℕ) := (t.cost + t.Δ + d*t.span) / t.m

structure Valid : Prop where
  box : t.W.Valid
  slack : t.W.err ≤ t.cost
  span : t.Δ ≤ t.span
  range : t.span ≤ t.T
  shot : 0 < t.j ∧ t.z ≤ t.T
  bonus : t.bonus.Good t.m t.W.err
  offset : t.z ≤ t.span ∨
    ∀ v, |t.bonus.u v| ≤ exp (-(M.constant d + d*t.T))

def Cheap (r : ℝ) : Prop := t.W.Thin t.prec r (M.value d t.p t.j) t.D

end Ticket

variable [Scope] (M : Mission) (d : ℕ) (t : ∀ [Tick], Ticket)

/-- Landing result at scalar level. -/
def Landed (κ : HR) : Prop :=
  ∃ r : ∀ [Tick], ℝ, Negligible κ (glim (r/t.m)) ∧ Often (t.Cheap M d r)

variable [Clock]

/-- Clock margin. -/
structure Season (T : ∀ [Tick], ℝ) : Prop where
  time : Huge (glim T)
  tall : PowerGap fuel (glim (stops T).P)

/-- Shallow version allows the chain; deep version used only
for the qualitative transfer (where box scale unrestricted). -/
structure Round (shallow : Prop) (κ : HR) : Prop extends Season t.T where
  valid : Often (t.Valid M d)
  deep : ¬ shallow → d = M.d ∧ Negligible base (glim ((t.T + t.cost)/t.m))
  mesh : shallow → Moderate rate (glim t.m)
  term : Moderate base κ
  long : glim t.T ≺ₙ glim t.m
  fee : Negligible κ (glim (t.bill d))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track
