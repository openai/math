module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Bay
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Binder
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Studio
public import OAI.NumberTheory.Langlands.GradingGrades

/-!
# The horizontal story on a bay

A horizontal reading at any width and layout. At fixed evaluation
*unit* the coefficient ring is held fixed (a volume), and readings
are available at general fixed multiples of the unit width.
We assemble a studio at every spool. Using the primary spools and
fall maps between active scenes makes a triptych.

This is an interface. It hides the passive lens and the machinery of
the horizontal category. Criteria relating a story to primitive
probes and heat experiments are separate. The concrete construction
of a story can use a fallback reading for ineligible layouts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Bay

variable {r : Run} (b : Bay r)

abbrev primary := r.primary b.W₁

abbrev major := r.major b.W₁

/-- Active flags at the spool's width. -/
abbrev Flags (s : Spool) := (b.S.win s.width).Flags

abbrev sky (s : Spool) : b.Flags s := b.S.vertical s.width

theorem resident_of_bright {θ : r.Ship} {w}
    (h : r.Bright b.W₁ (fun i => (θ i).j) w) : b.Resident w θ := by
  have : 0 < r.P.Q := LT.lt.trans_le Nat.zero_lt_one (one_lt_resCard _).le
  filter_upwards [h] with i hi
  exact (div_le_iff₀ (by positivity)).mp hi

theorem resident_primary {θ : r.Ship} {w} (h : r.Docked w θ) :
    b.Resident (b.primary w).width θ :=
  b.resident_of_bright (r.primary_bright _ h.third)

structure Volume (u : ℕ → PosReal) where
  R : Type
  [ring : Ring R]
  binder : Binder r b.Mark (r.fuel b.W₁ u) R
  book (L : PosReal) (θ : r.Ship) : SplitBook (Matrix r.C.I r.C.I R) (b.Flags ⟨u, L⟩)

attribute [instance] Volume.ring

structure Story where
  vol : ∀ u, b.Volume u
  complete (s : Spool) : CompleteSpace (b.Flags s)
  fall (phase : Phase) : b.Flags (b.primary phase.broad) → b.Flags (b.primary phase.narrow)

namespace Story

variable {b} (g : b.Story)

abbrev R (s : Spool) := (g.vol s.u).R

abbrev binder (s : Spool) := (g.vol s.u).binder

abbrev ink (s : Spool) := (g.binder s).ink

abbrev post (s : Spool) := (g.ink s).post

abbrev book (s : Spool) (θ : r.Ship) : SplitBook (Matrix r.C.I r.C.I (g.R s)) (b.Flags s) :=
  (g.vol s.u).book s.L θ

@[reducible]
def studio (s : Spool) : Studio r b.Mark where
  R := g.R s
  ink := g.ink s
  S := b.Flags s
  complete := g.complete s
  book := g.book s

@[reducible]
def triptych : Triptych r b.Mark where
  stage w := g.studio (b.primary w)
  fall := g.fall

/-- Criteria on a story that don't need other data.
Book statements apply even to fallback layouts. -/
structure Sound : Prop where
  regular (s) : (g.studio s).Regular
  level (s θ) {e} (h : IsIdempotentElem e) :
    pairing (b.sky s) ((g.book s θ).pos e) = 0 ∧
    pairing (b.sky s) ((g.book s θ).neg e) = 0
  radius (phase x) : dist (g.fall phase x) 0 ≤ dist x 0
  test_le (phase x y) : b.S.test (b.major phase) x y ≤ pairing (g.fall phase x) y

theorem primary_truth (w d) :
    r.TrueDye w ((g.triptych.stage w).ink.dye d) :=
  (g.binder _).primary_truth _

variable {g} in
theorem Sound.pairing_le (h : g.Sound) (phase x) {y z}
    (hy : b.S.Grades (b.major phase) y z) : pairing x y ≤ pairing (g.fall phase x) z :=
  (hy.le_test x).trans (h.test_le ..)

end Story

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Bay
