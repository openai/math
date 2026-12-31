module

public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Approximation queries

A year-local, single-variable tool for arithmetic placement assays.

A query has a countable list of approximation tests on its answer.
One can bundle simultaneous tests. A yearwise selector produces
a single series of answers achieving the limiting goal under **any**
change of season (era) admitting even just finite solvability.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter

abbrev Query (X : Type*) := ℕ → X → Prop

namespace Query

variable {I J : Type*} {X : I → Type*} {U : Filter I} {V : Filter J}
  {q : ∀ i, Query (X i)} {x : ∀ i, X i}

def Pass (U : Filter I) (q : ∀ i, Query (X i)) (x : ∀ i, X i) : Prop :=
  ∀ n, ∀ᶠ i in U, q i n (x i)

def Possible (U : Filter I) (q : ∀ i, Query (X i)) : Prop :=
  ∀ n : ℕ, ∀ᶠ i in U, ∃ x, ∀ m < n, q i m x

lemma Pass.possible (h : Pass U q x) : Possible U q := by
  intro n
  have : ∀ᶠ i in U, ∀ m : Fin n, q i m (x i) := eventually_all.mpr fun m => h m
  exact this.mono fun i hi => ⟨x i, fun m hm => hi ⟨m,hm⟩⟩

section
variable {R : Type*} [Nonempty R]

def pick (f : Query R) (k : ℕ) : R :=
  Classical.epsilon fun x => ∀ n ≤ k, (∃ y, ∀ m < n, f m y) → ∀ m < n, f m x


theorem pick_spec (f : Query R) (k : ℕ) :
    ∀ n ≤ k, (∃ y, ∀ m < n, f m y) → ∀ m < n, f m (pick f k) := by
  let P (x : R) := ∀ n ≤ k, (∃ y, ∀ m < n, f m y) → ∀ m < n, f m x
  refine Classical.epsilon_spec (p := P) ?_
  classical
  let p (n : ℕ) := ∃ y, ∀ m < n, f m y
  have : p (Nat.findGreatest p k) :=
    Nat.findGreatest_spec (Nat.zero_le k) (show p 0 from ⟨Classical.ofNonempty, by simp⟩)
  obtain ⟨x,hx⟩ := this
  exact ⟨x, fun n hn h m hm => hx m (hm.trans_le
    (Nat.le_findGreatest hn (show p n from h)))⟩

end

theorem Possible.pass [∀ i, Nonempty (X i)] {k : I → ℕ} (h : Possible U q)
    (hk : Tendsto k U atTop) : Pass U q (fun i => pick (q i) (k i)) := by
  intro n
  filter_upwards [h (n+1), hk.eventually (eventually_ge_atTop (n+1))] with i hy kn
  exact pick_spec (q i) (k i) (n+1) kn hy n (Nat.lt_succ_self n)

theorem Pass.reindex (h : Pass U q x) {r : J → I} (hr : Tendsto r V U) :
    Pass V (fun j => q (r j)) (fun j => x (r j)) :=
  fun n => hr.eventually (h n)


section

variable {ι : Type*}

def joint {R : Type*} (q : ι → Query R) : Query R := fun n x => ∀ l, q l n x

lemma Pass.joint {q : ι → ∀ i, Query (X i)}
    (h : Pass U (fun i => joint (fun l => q l i)) x) (l : ι) :
    Pass U (q l) x :=
  fun n => (h n).mono fun _ hi => hi l

lemma pass_joint [Finite ι] {q : ι → ∀ i, Query (X i)} :
    Pass U (fun i => joint (fun l => q l i)) x ↔ ∀ l, Pass U (q l) x :=
  ⟨Pass.joint, fun h n => eventually_all.mpr fun l => h l n⟩

/-- If each finite group of tests can be met asymptotically, together. -/
lemma possible_joint [Finite ι] {q : ι → ∀ i, Query (X i)}
    (h : ∀ n : ℕ, ∃ x : ∀ i, X i, ∀ l, ∀ m < n, ∀ᶠ i in U, q l i m (x i)) :
    Possible U (fun i => joint (fun l => q l i)) := by
  intro n
  obtain ⟨x,hx⟩ := h n
  have t : ∀ᶠ i in U, ∀ m : Fin n, ∀ l, q l i m (x i) :=
    eventually_all.mpr fun m => eventually_all.mpr fun l => hx l _ m.2
  exact t.mono fun i hi => ⟨x i, fun m hm => hi ⟨m,hm⟩⟩

end

def toll (n : ℕ) : ℝ := 1 / (n + 1)

theorem toll_pos (n : ℕ) : 0 < toll n :=
  one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)


theorem toll_anti : Antitone toll :=
  fun _ _ h => one_div_le_one_div_of_le
    (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one) (by gcongr)

theorem exists_toll_lt {ε : ℝ} (h : 0 < ε) (k : ℕ) :
    ∃ n ≥ k, toll n < ε := by
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt h
  exact ⟨max k m,le_max_left _ _,lt_of_le_of_lt (toll_anti <| le_max_right k m) hm⟩


/-- Lag tests: run after the decision, perhaps supplying a canonical representative. -/
def after {R : Type*} {Y : J → Type*} (V : Filter J)
    (f : R → ∀ j, Y j) (q : ∀ j, Query (Y j)) : Query R :=
  fun n x => ∀ᶠ j in V, q j n (f x j)


end Query
end OAI.NumberTheory.Langlands.LatticeModifications

