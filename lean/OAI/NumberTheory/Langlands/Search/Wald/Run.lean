module

public import OAI.NumberTheory.Langlands.Search.Window
public import OAI.NumberTheory.Langlands.Search.Wald.Walk

/-!
# Wald search leaves and deterministic separation

For each axis we test lanes organized into `k` blocks. Each lane handles `L` candidate
labels with a rejection walk. In a successful search, exactly one candidate wins per
axis, and we also select an offset bin just after the first axis. At the end we witness
the spike in that bin.

Lanes in blocks after a winner are unnecessary but are tested as well (the geometric
construction should place them after the entire winner payload).

This file specifies the readings and checks for each successful leaf and what earlier
decision data a reading may depend on. It proves the separation lemma: among any
non-singleton set of leaves, two are incompatible on readings common to the set.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Search.Wald

def turns (g n : ℕ) : ℕ := T g n ^ 2
abbrev Turn (g n : ℕ) := Fin (turns g n)

lemma turns_pos (g n : ℕ) : 0 < turns g n := pow_pos (T_pos ..) _

instance (g n : ℕ) : NeZero (turns g n) := ⟨(turns_pos ..).ne'⟩

abbrev Lane (g n k : ℕ) := Fin k × Θ n × Fin (T g n)

/-- Readings. The scan is available for all shifts but we will only check
witnesses in the winning bin. -/
inductive Read (g n k : ℕ)
  | test (a : Ax g) (i : Lane g n k) (t : Turn g n)
  | pilot (s : Win g n)
  | scan (s : Win g n)

structure Run (g n k : ℕ) where
  /-- Number of candidates in each lane on an axis. -/
  L : Ax g → ℕ
  /-- Single-reading variance (also determines the drift). -/
  v : Bin n → Ax g → Lane g n k → ℝ
  /-- Rejection threshold step. -/
  ε : ℝ
  /-- Offset in the spike height threshold. -/
  z : ℝ

variable {g n k : ℕ}

/-- Pilot check. -/
def wins (b : Bin n) (p : Win g n → ℝ) : Prop :=
  ∃ i, ∀ s : Win g n, s.1 ≠ b → p s < p (b, i)

/-- First spike in a bin. -/
def firstSpike (s : Win g n) (z : ℝ) (x : Win g n → ℝ) : Prop :=
  target g n z ≤ x s ∧ ∀ i < s.2, x (s.1, i) < target g n z

lemma wins_unique {b b' : Bin n} {p : Win g n → ℝ}
    (h : wins b p) (h' : wins b' p) : b = b' := by
  by_contra ne
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := h'
  exact (hi (b', j) (Ne.symm ne)).not_gt (hj (b, i) ne)

lemma firstSpike_unique {b : Bin n} {i j : Tick g n} {z : ℝ} {x : Win g n → ℝ}
    (h : firstSpike (b, i) z x) (h' : firstSpike (b, j) z x) : i = j :=
  le_antisymm (le_of_not_gt fun e => (h.2 _ e).not_ge h'.1)
    (le_of_not_gt fun e => (h'.2 _ e).not_ge h.1)

lemma firstSpike_exists {b : Bin n} {z : ℝ} {x : Win g n → ℝ}
    (h : ∃ i, target g n z ≤ x (b, i)) : ∃ i, firstSpike (b, i) z x := by
  let S := Finset.univ.filter (fun i => target g n z ≤ x (b, i))
  have m {i} : i ∈ S ↔ target g n z ≤ x (b, i) := by simp [S]
  have hS : S.Nonempty := h.imp fun _ => m.mpr
  exact ⟨S.min' hS, m.mp (S.min'_mem hS),
    fun j hj => lt_of_not_ge fun e => hj.not_ge (S.min'_le _ (m.mpr e))⟩

namespace Run
variable (r : Run g n k)

abbrev Winners := ∀ a, Lane g n k × Fin (r.L a)
abbrev Batch := Bin n × r.Winners
abbrev Traj := ∀ a, Lane g n k → Turn g n → Fin (r.L a + 1)
abbrev Record := r.Traj × Tick g n
abbrev Leaf := r.Batch × r.Record

/-- Reported final candidate in a lane. -/
def report (w : r.Batch) (a : Ax g) (i : Lane g n k) : Fin (r.L a + 1) :=
  if i = (w.2 a).1 then (w.2 a).2.castSucc else Fin.last _

section Projections
variable {r : Run g n k} (l : r.Leaf)
abbrev Leaf.bin := l.1.1
abbrev Leaf.win := l.1.2
abbrev Leaf.traj := l.2.1
abbrev Leaf.shift : Win g n := (l.bin, l.2.2)
end Projections

/-- Increments used for rejection. -/
def increments (b : Bin n) (x : Read g n k → ℝ) (a : Ax g) (i : Lane g n k)
    (t : Turn g n) : ℝ :=
  x (.test a i t) - drift r.ε (r.v b a i)

/-- The tests defining a successful leaf. -/
def event (l : r.Leaf) : Set (Read g n k → ℝ) :=
  {x | (∀ a i, passes r.ε (r.increments l.bin x a i) (l.traj a i) (r.report l.1 a i)) ∧
    wins l.bin (fun s => x (.pilot s)) ∧
    firstSpike l.shift r.z (fun s => x (.scan s))}

lemma measurable_event (l : r.Leaf) : MeasurableSet (r.event l) := by
  unfold event wins firstSpike increments
  exact measurableSet_setOfPred.mpr (by fun_prop)

lemma report_inj {w w' : r.Batch} {a : Ax g}
    (h : r.report w a (w.2 a).1 = r.report w' a (w.2 a).1) : w.2 a = w'.2 a := by
  rw [report, ite_eq_left rfl, report] at h
  split at h
  next e => exact Prod.ext e (Fin.castSucc_injective _ h)
  next => exact False.elim ((w.2 a).2.isLt.ne (congrArg Fin.val h))

/-! ### Causal dependence -/

/-- Agreement of all decisions on one axis. -/
structure Same (l m : r.Leaf) (a : Ax g) : Prop where
  win : l.win a = m.win a
  traj : l.traj a = m.traj a

/-- Agreement through the entrance of an axis. -/
structure Entry (l m : r.Leaf) (a : Ax g) : Prop where
  prev : ∀ c, c < a → r.Same l m c
  bin : a ≠ 0 → l.bin = m.bin

/-- Agreement through the entrance of a block. -/
structure Start (l m : r.Leaf) (a : Ax g) (b : Fin k) : Prop
    extends Entry r l m a where
  earlier (i) : i.1 < b → l.traj a i = m.traj a i
  win : ((l.win a).1.1 < b ∨ (m.win a).1.1 < b) → l.win a = m.win a

/-- Sufficient agreement for readings at one turn in a block. -/
structure Ready (l m : r.Leaf) (a : Ax g) (b : Fin k) (t : Turn g n) : Prop
    extends Start r l m a b where
  here (i) : i.1 = b → l.traj a i t = m.traj a i t

/-- Agreement sufficient for a reading to be known on both leaves. -/
def known (l m : r.Leaf) : Read g n k → Prop
  | .test a i t => r.Ready l m a i.1 t
  | .pilot _ => r.Same l m 0
  | .scan _ => l.1 = m.1 ∧ l.traj = m.traj

/-- If within a set every pair of leaves is compatible on readings known to all
(from the first leaf of the pair), that set has at most one element. -/
def Separated : Prop :=
  ∀ S : Set r.Leaf,
    (∀ l ∈ S, ∀ m ∈ S, ∃ x ∈ r.event l, ∃ y ∈ r.event m,
      ∀ d, (∀ n' ∈ S, r.known l n' d) → x d = y d) →
    S.Subsingleton

end Run
end OAI.NumberTheory.Langlands.Search.Wald
end
end

namespace OAI.NumberTheory.Langlands.Search.Wald.Run

variable {g n k : ℕ} {r : Run g n k}
  (hε : 0 < r.ε) (hv : ∀ u v, r.v u 0 = r.v v 0)
  {α : Type} {f : α → r.Leaf}
  (compat : ∀ p q, ∃ x ∈ r.event (f p), ∃ y ∈ r.event (f q),
    ∀ d, (∀ s, r.known (f p) (f s) d) → x d = y d)

private def done (f : α → r.Leaf) (a : Ax g) (b : Fin k) : Prop :=
  ∀ p q i, i.1 = b →
    (f p).traj a i = (f q).traj a i ∧
    r.report (f p).1 a i = r.report (f q).1 a i

include hε hv compat in
private lemma block {a : Ax g} {b : Fin k}
    (st : ∀ p q, r.Start (f p) (f q) a b) : done f a b := by
  have v (p q) : r.v (f p).bin a = r.v (f q).bin a := by
    by_cases e : a = 0
    · rw [e]
      exact hv ..
    · rw [(st p q).bin e]
  have ready (t : Turn g n) : ∀ p q, r.Ready (f p) (f q) a b t := by
    induction t using WellFoundedLT.induction with
    | ind t ih =>
      intro p q
      refine ⟨st p q, fun i hi => ?_⟩
      obtain ⟨x, hx, y, hy, he⟩ := compat p q
      refine legal_forces hε ((hx.1 a i).1 t) ((hy.1 a i).1 t) (fun u hu => ?_)
      rw [increments, increments, v p q, he]
      intro s
      rw [known, hi]
      exact ih u hu p s
  intro p q i hi
  refine ⟨funext fun t => (ready t p q).here i hi, ?_⟩
  obtain ⟨x, hx, y, hy, he⟩ := compat p q
  refine legal_forces hε (hx.1 a i).2 (hy.1 a i).2 (fun u _ => ?_)
  rw [increments, increments, v p q, he]
  intro s
  rw [known, hi]
  exact ready u p s

include hε hv compat in
private lemma axis {a : Ax g} (ent : ∀ p q, r.Entry (f p) (f q) a) :
    ∀ p q, r.Same (f p) (f q) a := by
  have blocks (b) : done f a b := by
    induction b using WellFoundedLT.induction with
    | ind b ih =>
      apply block hε hv compat
      intro p q
      refine ⟨ent p q, fun i hi => (ih _ hi p q i rfl).1, ?_⟩
      rintro (h | h)
      · exact r.report_inj (ih _ h p q _ rfl).2
      · exact (r.report_inj (ih _ h q p _ rfl).2).symm
  intro p q
  exact ⟨r.report_inj (blocks _ p q _ rfl).2, funext fun i => (blocks _ p q i rfl).1⟩

include compat in
private lemma bin (hs : ∀ p q, r.Same (f p) (f q) 0) (p q) :
    (f p).bin = (f q).bin := by
  obtain ⟨x, hx, y, hy, he⟩ := compat p q
  have e : (fun s => x (.pilot s)) = (fun s => y (.pilot s)) :=
    funext fun _ => he _ (fun _ => hs ..)
  exact wins_unique (e ▸ hx.2.1) hy.2.1

include hε hv compat in
private lemma forced (p q) : f p = f q := by
  have hs (a) : ∀ u v, r.Same (f u) (f v) a := by
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      apply axis hε hv compat
      exact fun u v => ⟨fun c hc => ih c hc u v, fun h =>
        bin compat (ih 0 (lt_of_le_of_ne (Fin.zero_le _) (Ne.symm h))) u v⟩
  have hb := bin compat (hs 0)
  have same (s) : (f p).1 = (f s).1 ∧ (f p).traj = (f s).traj :=
    ⟨Prod.ext (hb p s) (funext fun a => (hs a p s).win),
      funext fun a => (hs a p s).traj⟩
  refine Prod.ext (same q).1 (Prod.ext (same q).2 ?_)
  obtain ⟨x, hx, y, hy, he⟩ := compat p q
  have e : (fun s => x (.scan s)) = (fun s => y (.scan s)) :=
    funext fun _ => he _ same
  have u := hx.2.2
  rw [e, Leaf.shift, hb p q] at u
  exact firstSpike_unique u hy.2.2

include hε hv in
public lemma separated : r.Separated := by
  intro S h l hl m hm
  refine forced hε hv (f := fun p : S => p.val) ?_ ⟨l, hl⟩ ⟨m, hm⟩
  intro p q
  obtain ⟨x, hx, y, hy, he⟩ := h p.val p.property q.val q.property
  exact ⟨x, hx, y, hy, fun d hd => he d fun s hs => hd ⟨s, hs⟩⟩

end OAI.NumberTheory.Langlands.Search.Wald.Run
