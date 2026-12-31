module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Ink
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Harbor
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Plain

/-!
# One stage of period calibration

A studio consists of horizontal evaluation and geometric arena.
No width parameter; singleton-stage arguments (including the final
charge comparisons) can be developed entirely here.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

namespace Run

variable (r : Run)

/-- Ships used in calibration stay at bounded shifts, and in the
final window use only the last shift J. -/
structure Docked (w : Window) (θ : r.Ship) : Prop where
  bound (i) : (θ i).j ≤ r.J i
  third (i) : w = .third → (θ i).j = r.J i

variable {r} in
theorem Docked.broad {phase : Phase} {θ} (h : r.Docked phase.narrow θ) :
    r.Docked phase.broad θ :=
  ⟨h.bound, fun _ e => by cases phase <;> cases e⟩

variable {r} in
theorem Docked.second {w} {θ} (h : r.Docked w θ) : r.Docked .second θ :=
  ⟨h.bound, fun _ e => by cases e⟩

variable {r} in
theorem Docked.first {w} {θ} (h : r.Docked w θ) : r.Docked .first θ :=
  ⟨h.bound, fun _ e => by cases e⟩

abbrev Mast := ℕ → AbsGal r.P.F

def board (g : r.Mast) (j : ℕ → ℕ) (h : r.Sail) : r.Ship :=
  fun i => ⟨g i, j i, h i⟩

theorem docked_board (w : Window) (g h) : r.Docked w (r.board g r.J h) :=
  ⟨fun _ => le_rfl, fun _ _ => rfl⟩

theorem exists_docked (w) : ∃ θ, r.Docked w θ := ⟨_, r.docked_board w 1 1⟩

end Run

namespace Pens

variable {r : Run} (P : Pens r)

def hShip (g : r.Mast) (s : P.H) : r.Ship :=
  r.board g (fun _ => 0) (P.hSail s)

def hShip' (g : r.Mast) : r.Ship :=
  r.board g (fun _ => 1) P.hSail'

def fShip (g : r.Mast) (k : r.C.Tags) (s : P.F k) : r.Ship :=
  r.board g (fun i => r.shift i k) (P.fSail k s)

def fShip' (g : r.Mast) : r.Ship :=
  r.board g r.J P.fSail'

theorem docked_hShip (g s) : r.Docked .first (P.hShip g s) :=
  ⟨fun _ => Nat.zero_le _, fun _ e => by cases e⟩

theorem docked_hShip' (g) : r.Docked .second (P.hShip' g) :=
  ⟨fun _ => Nat.succ_le_succ (Nat.zero_le _), fun _ e => by cases e⟩

theorem docked_fShip (g k s) : r.Docked .second (P.fShip g k s) :=
  ⟨fun _ => (r.c.shift_lt _ _).le, fun _ e => by cases e⟩

theorem docked_fShip' (g) : r.Docked .third (P.fShip' g) :=
  r.docked_board ..

end Pens

structure Studio (r : Run) (M : ℕ → Type) where
  R : Type
  [ring : Ring R]
  ink : Ink r M R
  S : Type
  [metric : MetricSpace S]
  [zero : Zero S]
  [cone : CAT0Cone S]
  [complete : CompleteSpace S]
  book : r.Ship → SplitBook (Matrix r.C.I r.C.I R) S

namespace Studio

attribute [instance] ring metric zero cone complete

variable {r : Run} {M : ℕ → Type} (s : Studio r M)

abbrev post : Postal r.kit M s.R := s.ink.post

/-- Book consistency and rank normalization. Requested on all layouts.
For ineligible layouts one can e.g. repeat the book of a default layout. -/
structure Regular : Prop where
  norm (θ) : (s.book θ).Normalized
  suffix_rk (θ i) :
    (s.book θ).rk (Matrix.single i i (s.post.hi false r.b)) = 1 - r.c.ε
  agree (θ θ') : MatchPlain s.post.proj (s.book θ) (s.book θ')

end Studio

/-- Three studios linked by maps on states. -/
structure Triptych (r : Run) (M : ℕ → Type) where
  stage : Window → Studio r M
  fall (phase : Phase) : (stage phase.broad).S → (stage phase.narrow).S

namespace Triptych

variable {r : Run} {M : ℕ → Type} (T : Triptych r M)

abbrev first := T.stage .first
abbrev second := T.stage .second
abbrev third := T.stage .third

end Triptych

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
