module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Reel
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Network
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Boxes

/-!
# Reels over two scales

A `Dial` specifies the sequence of small lengths n. Every per-word entropy is divided
by n. The large words can have normalized entropy tending to infinity, and we only
require here that the prefix depth is O(n). Repetitions are for diluting the losses
of page estimates, and may be chosen arbitrarily large in the construction.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

open Analysis.Langlands Combinatorics.Langlands

open _root_.Filter Topology

lemma sn_zero_of_tendsto {f : ℕ → ℝ} (h : Tendsto f atTop (𝓝 0)) : sn f = 0 := by
  apply (sn_eq_zero f).mpr
  rw [infinitesimal_iff]
  intro n
  have hf : Tendsto (fun i => (n : ℝ) * |f i|) U.f (𝓝 0) := by
    simpa using (h.abs.const_mul (n : ℝ)).mono_left UFrame.omega_le_atTop
  exact hf.eventually (gt_mem_nhds zero_lt_one)

structure Dial where
  n : ℕ → ℕ
  two (j) : 2 ≤ n j
  grows : Tendsto n atTop atTop
  copies : ℕ → ℕ+
  pages : TwoChainPages

namespace Dial
variable (d : Dial)

abbrev κ (j : ℕ) := Fin (d.copies j)
def rate (j : ℕ) : ℝ := (d.n j : ℝ)⁻¹

lemma pos (j : ℕ) : 0 < (d.n j : ℝ) := by
  exact_mod_cast Nat.lt_of_lt_of_le (by decide) (d.two j)

lemma rate_pos (j : ℕ) : 0 < d.rate j := inv_pos.mpr (d.pos j)

def unit : Allowance where
  cost j := Real.sqrt (d.n j)
  one_le j := Real.one_le_sqrt.mpr (by exact_mod_cast (d.two j).trans' (by decide))

lemma grows_real : Tendsto (fun j => (d.n j : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp d.grows

lemma rate_mul (j : ℕ) : d.rate j * (d.n j : ℝ) = 1 := inv_mul_cancel₀ (d.pos j).ne'

lemma unit_tendsto : Tendsto (d.rate * d.unit.cost) atTop (𝓝 0) := by
  suffices d.rate * d.unit.cost = fun j => (Real.sqrt (d.n j))⁻¹ from
    this.symm ▸ (Real.tendsto_sqrt_atTop.comp d.grows_real).inv_tendsto_atTop
  funext j
  have hp := d.pos j
  show (_ : ℝ)⁻¹ * Real.sqrt _ = _
  field_simp
  exact Real.sq_sqrt hp.le

end Dial

/-- Sequence of words and their repeated pad. The short prefix and prefix
always have bounded entropy at the dial scale. -/
structure Tape (S : Spindle) (d : Dial) where
  atReel : ℕ → Reel S
  digit (j) : digitLoss (d.κ j → (atReel j).W) ≤ Nat.card (d.κ j)
  split : ∃ c, ∀ j, SplitCost (atReel j).W c
  bound : ∃ c : ℝ, ∀ j, ((atReel j).p : ℝ) ≤ c * d.n j

namespace Tape
variable {S : Spindle} {d : Dial} (t : Tape S d)

instance : CoeFun (Tape S d) (fun _ => ℕ → Reel S) := ⟨atReel⟩

abbrev pad : Pad where
  W j := (t j).W
  κ := d.κ
  finκ _ := inferInstance
  neκ _ := inferInstance
  rate := d.rate
  rate_pos := d.rate_pos
  unit := d.unit
  unit_zero := sn_zero_of_tendsto d.unit_tendsto
  digit := t.digit
  pages := d.pages
  split := t.split

abbrev paper := t.pad.paper

/-- Setting where the low short prefix is the entire prefix. -/
def Flush : Prop := ∀ j, (t j).shortKer = (t j).prefKer

end Tape

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

end
end

/-!
# Dynamic states for a tape on a run

* `Program`: the sequence of schedules.
* `Ready`: For use early on. Passing certain tests. This includes positivity
  on all box readings, and safety against negative tests hiding bodies in
  the passive-prefix kernel.
* `Issued`: For late layouts. The state is funded and has admissions for
  projected boxes and for the passive kernel. Importantly, we assign a
  *payment* and this is a parameter of the predicate. Everything in Issued
  passes through grading along with that payment.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

variable {S : Spindle} {d : Dial} {I : Tags} {b : Run} {J : Type}

namespace Tape
variable (t : Tape S d)

def pref : Kernel t.pad := fun n => (t n).prefKer
def short : Kernel t.pad := fun n => (t n).shortKer
def base : Kernel t.pad := fun n => (t n).base
def reserve : Kernel t.pad := fun n => (t n).reserve
def inner : Kernel t.pad := fun n => (t n).inner

lemma pref_base : t.pref ≤ t.base := fun _ => Reel.pref_base _
lemma base_reserve : t.base ≤ t.reserve := fun _ => Reel.base_reserve _
lemma inner_base : t.inner ≤ t.base := fun _ => Reel.inner_base _

def fee (a : ℕ) : Fee t.pad := ⟨t.base, t.reserve, t.base_reserve, a⟩
def upgrade (a : ℕ) : Fee t.pad := ⟨t.inner, t.base, t.inner_base, a⟩

abbrev Rows (I : Tags) := ∀ n, I n → (t n).W

def crate (u : t.Rows I) (r : ℕ → ℝ) : Pack t.pad I :=
  fun n i => box (t n).red (r n) (rowDot (u n i))

/-- Closing with the passive kernel, "in the vault". -/
def vault (A : Pack t.pad I) : Pack t.pad I := A ⊓ blanket t.inner

end Tape

/-- A family sequence for a fixed set of slots. -/
abbrev Request (b : Run) (J : Type) := ∀ n, Family (b n) J

namespace Request
variable (f : Request b J)

abbrev base : b.High := fun n => (f n).base
abbrev tag := b.O f.base
abbrev side (j : J) : b.High := fun n => (f n).side j
lemma late : b.Late f.base := fun _ => Family.late_base _
lemma side_late (j) : b.Late (f.side j) := fun _ => Family.late _ j
abbrev link (j) : Route f.tag (b.O (f.side j)) := fun n => (f n).link j

abbrev sheet {P : Pad} {T : Tube.{0}} (X : Late T P b) := X.endSheet f.base f.late

end Request

structure Program (t : Tape S d) (b : Run) where
  k : ℕ
  h : ℕ
  calls : ∀ n, Calls (b n) S.ι (t n).R
  ok : ∀ n, (t n).OK (d.n n) k h (calls n)

namespace Program

variable {t : Tape S d} (p : Program t b)

abbrev low (i : S.ι) : b.Low := fun n => (p.calls n).low i
abbrev col (i) : t.Rows (b.L (p.low i)) := fun n => (p.calls n).col i
abbrev row (h) : t.Rows (b.H h) := fun n => (p.calls n).row (h n)
abbrev proj (h) : t.Rows (b.O h) := fun n => (p.calls n).proj (h n)
def radius (h : b.High) (n) := (p.calls n).radius (h n)
lemma radius_nonneg (h) : 0 ≤ p.radius h := fun n => (p.ok n).basic.nonneg _

def shadow (h) : Pack t.pad (b.O h) := t.crate (p.proj h) (p.radius h)

def payload [Fintype J] (f : Request b J) : Pack t.pad f.tag :=
  Finset.univ.inf fun j => along (f.link j) (p.shadow (f.side j))

/-- Number of sharp sides combined for one passive line. -/
def recLines := Fintype.card (Lines p.h)
/-- Multiplicity budget to recover passive reading (a.k.a. inner kernel). -/
def coreCost := max 1 (Fintype.card S.v * p.recLines)
/-- Budget for core and one row. -/
def cost := 1 + p.coreCost
lemma cost_pos : 0 < p.cost := Nat.add_pos_left Nat.one_pos _
/-- Budget for core and a payload. -/
def price (J : Type) [Fintype J] := (Fintype.card J + 1) * p.cost
/-- Loss factor. -/
def factor := Fintype.card S.ι * p.cost

variable {T : Tube.{0}}

structure Ready (X : Early T t.pad b) (z : Pt T) : Prop where
  bd : Bd z
  pass (h r) : p.radius h ≤ r → 0 ≤ z ⬝ (X.hi h).pos (t.crate (p.row h) r)
  safe (h) {A : Pack t.pad (b.H h)} :
    Good A → A ≤ blanket t.base → 0 ≤ z ⬝ (X.hi h).neg A

structure Issued (X : Late T t.pad b) (a : ℕ) (z : Pt T) (ρ : H) : Prop where
  root : (t.fee a).Funded X.root z ρ
  core : (t.fee a).Admits X.root z ρ (blanket t.inner) p.coreCost
  funded (h l) : (t.fee a).Funded (X.endSheet h l) z ρ
  admits (h l) : (t.fee a).Admits (X.endSheet h l) z ρ (t.vault (p.shadow h)) p.cost

end Program

/-- Main recovery step: at the critical-matching arena, we can switch to late
layouts, preserving the payment thenceforth. -/
def Issuance : Prop :=
  ∀ {S : Spindle} {d : Dial} {t : Tape S d} {b : Run} {p : Program t b}
    {T : Tube.{0}} {X : Early T t.pad b}, X.Matched →
    ∀ {z}, p.Ready X z → ∀ {a ρ}, ρ ≤ z ⬝ (t.fee a).due X.root →
      p.Issued X.late a z ρ

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
