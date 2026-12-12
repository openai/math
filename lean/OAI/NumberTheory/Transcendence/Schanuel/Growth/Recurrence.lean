module

public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Lattice
public import OAI.NumberTheory.Transcendence.Schanuel.Recurrence.Tree

/-!
# Normalization and joint recurrence

When possible, normalization chooses a state in the prescribed normal class
at squared distance zero from the given state.
The joint projection uses orbit trees to select a common fixed point.
-/

public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState

open Filter
open scoped Alphabet unitInterval

variable {ι : Type*} {B : ScaledFamily ι} {X : ι → Type}
variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]

@[expose] section

structure Local (x y : LimitState B X) : Prop where
  finite : ∃ c : ℝ, D x y ≤ algebraMap ℝ _ c
  finite' : ∃ c : ℝ, D y x ≤ algebraMap ℝ _ c

def fee (x y : LimitState B X) (s : ℝ) : RealGerm B.U := D x y - D (x.shift (-s)) y

/-- Right-continuity at zero of shifted D's. -/
def Soft (x y : LimitState B X) : Prop :=
  ∀ ε > (0:ℝ), ∃ s > (0:ℝ), fee x y s ≤ algebraMap ℝ _ ε

structure Normal (x y : LimitState B X) : Prop extends Local x y where
  soft : Soft x y
  soft' : Soft y x

def SqLim (x : ℕ → LimitState B X) (y : LimitState B X) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ n in atTop, sq (x n) y ≤ algebraMap ℝ _ ε

/-- d-order. -/
def SqLE (x y : LimitState B X) : Prop := sq x (x ⊓ y) = 0

end

/-- Normalize x w.r.t. reference point r. -/
def normalize (r x : LimitState B X) : LimitState B X := by
  classical
  exact if h : ∃ y, Normal r y ∧ sq x y = 0 then h.choose else r

theorem normalize_of_exists {r x : LimitState B X} (h : ∃ y, Normal r y ∧ sq x y = 0) :
    Normal r (normalize r x) ∧ sq x (normalize r x) = 0 := by
  rw [normalize, dite_eq_left h]
  exact h.choose_spec

variable {A : Type*}

@[expose] section

structure Here (r x : LimitState B X) : Prop where
  band : Band 0 1 x
  normal : Normal r x

/-- A system of return operations contracting D and squared distance,
the latter in particular on local pairs. -/
structure Nice (T : A → LimitState B X → LimitState B X) (r : LimitState B X) : Prop where
  band : Band 0 1 r
  stays (a) {x} : Band 0 1 x → Band 0 1 (T a x)
  seed (a) : sq (T a r) r = 0
  D_le (a) {x y} : Band 0 1 x → Band 0 1 y → D (T a x) (T a y) ≤ D x y
  sq_le (a) {x y} : Band 0 1 x → Band 0 1 y → Local x y → sq (T a x) (T a y) ≤ sq x y

def turn (T : A → LimitState B X → LimitState B X) (r : LimitState B X) (a : A) (x : LimitState B X) : LimitState B X :=
  normalize r (T a x)

def evalTree (T : A → LimitState B X → LimitState B X) (r x : LimitState B X) (t : Recurrence.Tree A) : LimitState B X :=
  t.run (turn T r) geo x

structure Fixed (T : A → LimitState B X → LimitState B X) (r x : LimitState B X) : Prop extends Here r x where
  sq_turn (a) : sq (T a x) x = 0

structure Projects (T : A → LimitState B X → LimitState B X) (r x y : LimitState B X) : Prop where
  fixed : Fixed T r y
  least {z} : Fixed T r z → sq x y ≤ sq x z

end

/-- Jointly recurrent projector. -/
def project (T : A → LimitState B X → LimitState B X) (r x : LimitState B X) : LimitState B X := by
  classical
  exact if h : ∃ y, Projects T r x y then h.choose else r

theorem projects_of_exists {T : A → LimitState B X → LimitState B X} {r x}
    (h : ∃ y, Projects T r x y) : Projects T r x (project T r x) := by
  rw [project, dite_eq_left h]
  exact h.choose_spec

end OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState
