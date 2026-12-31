module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Sheet
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.SplitBody
public import OAI.NumberTheory.Langlands.HideDefs
public import OAI.NumberTheory.Langlands.BodyCopies

/-!
# Repeated words for the Jordan estimate

* `Allowance`: reference scale of cheap costs. In the application,
  about √n, where n→∞ is the small-word scale. Thus cheap costs have
  infinitesimal entropy at scale n.
* `Pad`: word sequence with repetitions which we'll choose arbitrarily
  large, absorbing digit losses.
* `Pack`: tagged family of bodies on single words. `Good`: cheap doubling cost.

Pad includes two ambient hypotheses: `TwoChainPages` from the page
packing theory (so taken as input in extraction proofs), and
availability of complements via the splitting lemma `SplitCost`,
to verify on our particular alphabets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

open Combinatorics.Langlands

structure Allowance where
  cost : ℕ → ℝ
  one_le : ∀ n, 1 ≤ cost n

theorem Allowance.nonneg (s : Allowance) (n : ℕ) : 0 ≤ s.cost n := zero_le_one.trans (s.one_le n)

variable {I J : Tags}

/-- A cost uniformly bounded at allowance scale. -/
def Cheap (s : Allowance) (f : ∀ n, I n → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n i, f n i ≤ C * s.cost n

namespace Cheap

variable {s : Allowance} {f g : ∀ n, I n → ℝ}

theorem of_le (hg : Cheap s g) (h : ∀ n i, f n i ≤ g n i) : Cheap s f := by
  obtain ⟨C, hC, hg⟩ := hg
  exact ⟨C, hC, fun n i => (h n i).trans (hg n i)⟩

theorem of_bdd (C : ℝ) (h : ∀ n i, f n i ≤ C) : Cheap s f := by
  refine ⟨max C 0, le_max_right .., fun n i => (h n i).trans ((le_max_left _ 0).trans ?_)⟩
  exact le_mul_of_one_le_right (le_max_right ..) (s.one_le n)

theorem const (C : ℝ) : Cheap s (fun n (_ : I n) => C) := of_bdd C (fun _ _ => le_rfl)

theorem self (s : Allowance) : Cheap s (fun n (_ : I n) => s.cost n) :=
  ⟨1, zero_le_one, fun _ _ => (one_mul _).symm.le⟩

theorem add (hf : Cheap s f) (hg : Cheap s g) :
    Cheap s (fun n i => f n i + g n i) := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  refine ⟨C+D, add_nonneg hC hD, fun n i => ?_⟩
  rw [add_mul]
  exact add_le_add (hf n i) (hg n i)

theorem mul (hf : Cheap s f) (k : ℝ) (hk : 0 ≤ k := by positivity) :
    Cheap s (fun n i => k * f n i) := by
  obtain ⟨C, hC, hf⟩ := hf
  refine ⟨k*C, mul_nonneg hk hC, fun n i => ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf n i) hk

theorem along (hf : Cheap s f) (a : Route J I) : Cheap s (along a f) := by
  obtain ⟨C, hC, hf⟩ := hf
  exact ⟨C, hC, fun _ _ => hf ..⟩

end Cheap

/-- Words and repetitions. -/
structure Pad where
  W : ℕ → Type
  [group : ∀ n, AddCommGroup (W n)]
  [fin : ∀ n, Finite (W n)]
  κ : ℕ → Type
  [finκ : ∀ n, Finite (κ n)]
  [neκ : ∀ n, Nonempty (κ n)]
  rate : ℕ → ℝ
  rate_pos : ∀ n, 0 < rate n
  unit : Allowance
  unit_zero : sn (rate * unit.cost) = 0
  digit : ∀ n, digitLoss (κ n → W n) ≤ Nat.card (κ n)
  pages : TwoChainPages
  split : ∃ c, ∀ n, SplitCost (W n) c

attribute [instance] Pad.group Pad.fin Pad.finκ Pad.neκ

namespace Pad

variable (P : Pad)

def count (n : ℕ) : ℝ := Nat.card (P.κ n)

theorem count_one_le (n : ℕ) : 1 ≤ P.count n := by
  unfold count
  exact_mod_cast (Nat.card_pos (α := P.κ n))

theorem count_pos (n : ℕ) : 0 < P.count n := zero_lt_one.trans_le (P.count_one_le n)

/-- Allowance on repetitions. -/
def total : Allowance where
  cost n := P.count n * P.unit.cost n
  one_le n := one_le_mul_of_one_le_of_one_le (P.count_one_le n) (P.unit.one_le n)

abbrev paper : Paper where
  Ω n := P.κ n → P.W n
  rate n := P.rate n / P.count n
  rate_pos n := div_pos (P.rate_pos n) (P.count_pos n)

end Pad

/-- Family of bodies on single words. -/
abbrev Pack (P : Pad) (I : Tags) := ∀ n, I n → Body (P.W n)

/-- Kernel subgroup on single words. -/
abbrev Subpack (P : Pad) (I : Tags) := ∀ n, I n → AddSubgroup (P.W n)

variable {P : Pad}

/-- Turn subgroup into body. -/
def pack (R : Subpack P I) : Pack P I := fun n i => Body.subgroup (R n i)

def meet (A B : Pack P I) : Pack P I := fun n i => (A n i).meet (B n i)

/-- Cheap doubling. -/
def Good (A : Pack P I) : Prop := Cheap P.unit (fun n i => (A n i).err)

/-- Cheap Ruzsa gap; implies both good. -/
def Similar (A B : Pack P I) : Prop := Cheap P.unit (fun n i => (A n i).gap (B n i))

/-- Soft: ordinary intersections also compute meets. -/
def Soft (A : Pack P I) : Prop :=
  ∀ k : ℕ, 0 < k → ∃ B, Similar A B ∧ k • B ≤ A

/-- Repeated body. -/
def copies (A : Pack P I) : ∀ n, I n → Body (P.paper.Ω n) :=
  fun n i => (A n i).copies (P.κ n)

/-- Family of readings. -/
abbrev Read (P : Paper) (I : Tags) := ∀ n, I n → Reading (P.Ω n)

/-- Canonical reading for a body. -/
def scan (A : Pack P I) : Read P.paper I := fun n i => (copies A n i).read

def Hides (r : Read P.paper I) (A : Pack P I) : Prop :=
  Cheap P.total (fun n i => (r n i).hideCost (copies A n i))

section

variable {Q : Paper}

def lit (r : Read Q I) : Ink Q I := fun n i => (r n i).point

def dark (r : Read Q I) : Ink Q I := fun n i => (r n i).negPoint

end

variable {T : Tube.{0}}

def Sheet.pos (S : Sheet T P.paper I) (A : Pack P I) : Pt T := S.ev (lit (scan A))

def Sheet.neg (S : Sheet T P.paper I) (A : Pack P I) : Pt T := S.ev (dark (scan A))

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
