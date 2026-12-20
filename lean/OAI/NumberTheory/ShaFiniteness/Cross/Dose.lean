module

public import OAI.NumberTheory.ShaFiniteness.Ops.BasicTheory

/-!
# Data of a charge in a folded square

Used in Activation and Cross.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.FS
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits

variable {D : Script} [TapeTheory] [FlagTheory.{1}] (S : FS D)

/-- Cheap nonpositive charge tuple at an active prime. -/
structure Dose (p : Nat.Primes) where
  active : Unram D.K p
  g : Levels
  Q : VPlace D.K p → S.State
  supports (v) : g.Supports (Q v)
  hi : g.hi = 0
  cheap (v) : Lives S.cheapLattice (Q v)

namespace Dose
variable {S} {p : Nat.Primes} (R : S.Dose p)

/-- Corresponding vertical history. -/
def hist : S.tape.Hist := S.charges R.g R.Q

/-- Price of charge. -/
def price : S.State := S.price R.Q

/-- Price of charge realized on slot. -/
def quoteOn (s : S.menu) : F (S.slot s).obj.Cut := push (S.realize s) R.price

def Fixed (k : Gate) : Prop := ∀ v, gateAct S.motion k (R.Q v) = R.Q v

lemma stored : S.Stored R.hist := S.stored_charges R.g R.Q R.active

lemma valid : S.Valid R.hist where
  active := R.stored.active
  fine := (S.on_charges ..).mpr fun v _ =>
    (S.mem_cheapLattice.mp (R.cheap v _)).nice.toFine

lemma hist_at : R.hist.At (fun v => v.1 = p) := S.charges_at R.g R.Q

lemma hist_cost : R.hist.cost = -R.g.lo :=
  (S.cost_charges R.g R.Q).trans (by rw [R.hi, zero_sub])

variable [BasicPriceTheory]

lemma cut_price (a : ℝ) :
    (cut R.price a : S.states).val = S.tape.hn R.hist (-a) :=
  S.cut_price R.active R.supports R.hi _

lemma nice_cut_price (a : ℝ) : S.Nice (cut R.price a : S.states).val :=
  S.nice_cut_price R.active R.supports _

lemma cut_quoteOn (s : S.menu) (a : ℝ) :
    cut (R.quoteOn s) a = S.view s (S.tape.hn R.hist (-a)) := by
  rw [← R.cut_price]
  exact (S.embed_realize s).toPush.cut_push ..

lemma len_price : len R.price = ∑ v, v.weight * len (R.Q v) :=
  S.len_price R.active R.Q

lemma deg_top : S.tape.deg R.hist ⊤ = len R.price :=
  S.deg_charges_top R.active R.supports R.hi

end Dose
end OAI.NumberTheory.ShaFiniteness.FS
