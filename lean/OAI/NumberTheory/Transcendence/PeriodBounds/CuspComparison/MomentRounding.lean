module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.DigitWindow
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.SmallError

/-! # A round of tests
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

variable [Digit]

def seat (k : ℝ) := (window_exists (le_max_left 1 k)).choose

lemma seat_ok {k} (hk : 1 ≤ k) : Window k (seat k) :=
  (show Window k (seat k) ↔ Window (max 1 k) (seat k) from by rw [max_eq_right hk]).mpr
    (window_exists (le_max_left 1 k)).choose_spec

variable {α : Type}

lemma seat_like {l : Filter α} {k : α → ℝ} (h : Tendsto k l atTop) :
    Like l k (fun i => (Digit.val:ℝ)^seat (k i)) := by
  have b : (1:ℝ) < Digit.val := by exact_mod_cast Digit.prime.one_lt
  refine ⟨Digit.val,by positivity,?_⟩
  filter_upwards [h.eventually (eventually_ge_atTop 1)] with i hi
  rw [mul_comm]
  exact ⟨(seat_ok hi).2, (seat_ok hi).1.trans (le_mul_of_one_le_left (by positivity) b.le)⟩

variable {A : α → Arena} {ι κ : Type} [Finite ι] [Finite κ]

/-- A round of tests at fractional-parts depth around log k. -/
structure Round
    (l : Filter α) (k : α → ℝ) (m : ∀ i, Meter (A i))
    (B : α → DigitBand ι) (z : ∀ i, κ → Labels (B i) → ℂ) : Prop where
  grows : Tendsto k l atTop
  cost : Cost l k m
  blocks : ∃ (lead : κ ↪ ι) (D : ℝ), 0 ≤ D ∧
    ∀ᶠ i in l, Blocks lead (seat (k i)) D (z i)

namespace Round

variable {l : Filter α} {k : α → ℝ} {m : ∀ i, Meter (A i)}

variable {B : α → DigitBand ι} {z : ∀ i, κ → Labels (B i) → ℂ}
variable (r : Round l k m B z)

def sq (_ : Round l k m B z) (t : Therm) (x : ∀ i, A i (Labels (B i))) (i) :=
  dist (x i) ((B i).step (A i) t 0) ^ 2 / Real.log (k i)

def goal (_ : Round l k m B z) (t : Therm) := (Nat.card κ:ℝ) * t.width ^ 2

structure Plays (_ : Round l k m B z) (t : Therm) (x : ∀ i, A i (Labels (B i))) : Prop where
  lower : ∀ᶠ i in l, Lower t.l (x i)
  pass : ∀ j, Pass l k id m t.u x (fun i => z i j)

structure Wins (t : Therm) (x : ∀ i, A i (Labels (B i))) : Prop extends Plays r t x where
  sq : Tendsto (r.sq t x) l (𝓝 (r.goal t))

variable {r} {t : Therm} {x y : ∀ i, A i (Labels (B i))}

omit [Finite ι] [Finite κ] in
lemma Plays.weak (h : r.Plays t x) :
    (∀ᶠ i in l, Lower t.l (x i)) ∧ ∀ j, Pass l k k m t.u x (fun i => z i j) :=
  ⟨h.1,fun j => (h.2 j).weaken⟩

lemma Plays.floor (h : r.Plays t x) : Floor l (r.goal t) (r.sq t x) := by
  obtain ⟨lead,D,d,B⟩ := r.blocks
  exact (r.cost r.grows t _ _ _ _ _ d (seat_like r.grows) B x h.weak).1

lemma Wins.near (hx : r.Wins t x) (hy : r.Wins t y) : Faint l k (fun i => dist (x i) (y i)) := by
  obtain ⟨lead,D,d,B⟩ := r.blocks
  exact (r.cost r.grows t _ _ _ _ _ d (seat_like r.grows) B x hx.toPlays.weak).2.1
    y hy.toPlays.weak hx.sq hy.sq

lemma Plays.winMany {w : ℝ} (e : w ^ 2 = r.goal t) (hx : r.Plays t x) (bound : ∃ C, ∀ᶠ i in l,
    dist (x i) ((B i).step (A i) t 0) ≤ w * √(Real.log (k i)) + C) :
    r.Wins t x := by
  obtain ⟨_,g,f⟩ := hx.floor
  obtain ⟨C,b⟩ := bound
  have u : Tendsto (fun i => (w + C / √(Real.log (k i))) ^ 2) l (𝓝 (r.goal t)) := by
    simpa only [add_zero, e] using ((faint_const r.grows C).const_add w).pow 2
  refine ⟨hx, tendsto_of_tendsto_of_tendsto_of_le_of_le' g u f ?_⟩
  filter_upwards [b, r.grows.eventually (eventually_gt_atTop 1)] with i hi ki
  have := Real.log_pos ki
  have root : 0 < √(Real.log (k i)) := by positivity
  rw [add_div_eq_mul_add_div _ _ root.ne']
  rw [div_pow, Real.sq_sqrt this.le, sq]
  gcongr

lemma Plays.win [Unique κ] (hx : r.Plays t x) (bound : ∃ C, ∀ᶠ i in l,
    dist (x i) ((B i).step (A i) t 0) ≤ t.width * √(Real.log (k i)) + C) :
    r.Wins t x :=
  hx.winMany (by simp [goal]) bound

end Round
end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
