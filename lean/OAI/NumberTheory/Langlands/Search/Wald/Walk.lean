module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# A finite rejection walk

Each lane works through a list of candidates, choosing the candidate index at every
time by how many negative levels have already been crossed. The choice only uses
strictly earlier increments. We allow levels to be skipped.

Here we give deterministic one-lane success lemmas.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Search.Wald

/-- Negative-drift subtraction in the rejection walk. With this choice we can lose
a `2 * ε` fraction of the intended signal and still have drift at least `v/2`. -/
def drift (ε v : ℝ) : ℝ := (1 / 2 - 2 * ε) * v

variable {R L : ℕ}

/-- Turns in a time interval, upper endpoint excluded. -/
def segment (R a t : ℕ) : Finset (Fin R) :=
  Finset.univ.filter fun j => a ≤ j.val ∧ j.val < t

@[simp] lemma mem_segment {a t : ℕ} {j : Fin R} :
    j ∈ segment R a t ↔ a ≤ j.val ∧ j.val < t := by simp [segment]

def total (z : Fin R → ℝ) (a t : ℕ) : ℝ :=
  ∑ j ∈ segment R a t, z j

variable {z z' : Fin R → ℝ}

lemma total_congr {a t : ℕ}
    (h : ∀ j : Fin R, a ≤ j.val → j.val < t → z j = z' j) :
    total z a t = total z' a t := by
  refine Finset.sum_congr rfl fun j hj => ?_
  exact h j (mem_segment.mp hj).1 (mem_segment.mp hj).2

lemma total_mono (h : ∀ j, z j ≤ z' j) (a t : ℕ) :
    total z a t ≤ total z' a t :=
  Finset.sum_le_sum fun _ _ => h _

variable (z)

@[simp] lemma total_same (a : ℕ) : total z a a = 0 :=
  Finset.sum_eq_zero fun _ hj => ((mem_segment.mp hj).1.not_gt (mem_segment.mp hj).2).elim

lemma total_end : total z 0 R = ∑ j, z j :=
  Finset.sum_congr (by ext; simp) fun _ _ => rfl

lemma total_break {a t : ℕ} (h : a ≤ t) :
    total z 0 t = total z 0 a + total z a t := by
  have eq : segment R 0 t = segment R 0 a ∪ segment R a t := by
    ext
    simp only [mem_segment, Finset.mem_union]
    omega
  have dis : Disjoint (segment R 0 a) (segment R a t) := by
    rw [Finset.disjoint_left]
    simp only [mem_segment]
    omega
  rw [total, eq, Finset.sum_union dis]
  rfl

lemma total_succ {a : ℕ} (h : a < R) :
    total z 0 (a + 1) = total z 0 a + z ⟨a, h⟩ := by
  have eq : segment R a (a + 1) = {⟨a, h⟩} := by
    ext
    simp only [mem_segment, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [total_break z (Nat.le_succ a)]
  simp [total, eq]

/-- Survival above the barrier `-q` for a walk started at time `a`. -/
def survives (z : Fin R → ℝ) (a : ℕ) (q : ℝ) : Prop :=
  ∀ t ≤ R, a ≤ t → -q < total z a t

def reached (ε : ℝ) (z : Fin R → ℝ) (t l : ℕ) : Prop :=
  ∃ u ≤ t, total z 0 u ≤ -(ε * l)

/-- Correct candidate index, including `Fin.last` for exhaustion. -/
def legal (ε : ℝ) (z : Fin R → ℝ) (t : ℕ) (c : Fin (L + 1)) : Prop :=
  reached ε z t c.val ∧ (c.val < L → ¬ reached ε z t (c.val + 1))

variable {z} {ε : ℝ} {t : ℕ}

lemma survives_mono (h : ∀ j, z j ≤ z' j) {a : ℕ} {q : ℝ}
    (hs : survives z a q) : survives z' a q :=
  fun t ht ha => (hs t ht ha).trans_le (total_mono h ..)

lemma reached_mono (hε : 0 < ε) {c d : ℕ} (h : c ≤ d) :
    reached ε z t d → reached ε z t c :=
  fun ⟨u, hu, e⟩ => ⟨u, hu, e.trans <| neg_le_neg <| mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr h) hε.le⟩

lemma legal_unique (hε : 0 < ε) {c d : Fin (L + 1)}
    (h : legal ε z t c) (h' : legal ε z t d) : c = d := by
  rcases lt_trichotomy c d with e | e | e
  · exact (h.2 (by omega) (reached_mono hε e h'.1)).elim
  · exact e
  · exact (h'.2 (by omega) (reached_mono hε e h.1)).elim

lemma legal_exists (ε : ℝ) (z : Fin R → ℝ) (t L : ℕ) :
    ∃ c : Fin (L + 1), legal ε z t c := by
  classical
  have h : reached ε z t 0 := ⟨0, t.zero_le, by simp⟩
  let m := Nat.findGreatest (reached ε z t) L
  have le : m ≤ L := Nat.findGreatest_le _
  refine ⟨⟨m, Nat.lt_succ_of_le le⟩, Nat.findGreatest_spec L.zero_le h,
    fun hm hr => ?_⟩
  exact (Nat.lt_succ_self m).not_ge (Nat.le_findGreatest hm hr)

lemma reached_congr (h : ∀ j : Fin R, j.val < t → z j = z' j) (c : ℕ) :
    reached ε z t c ↔ reached ε z' t c := by
  refine exists_congr fun u => and_congr_right fun hu => ?_
  rw [total_congr (fun j _ hj => h j (hj.trans_le hu))]

lemma legal_congr (h : ∀ j : Fin R, j.val < t → z j = z' j)
    (c : Fin (L + 1)) :
    legal ε z t c ↔ legal ε z' t c := by
  unfold legal
  rw [reached_congr h, reached_congr h]

lemma legal_forces (hε : 0 < ε) {c d : Fin (L + 1)}
    (h : legal ε z t c) (h' : legal ε z' t d)
    (he : ∀ j : Fin R, j.val < t → z j = z' j) : c = d :=
  legal_unique hε ((legal_congr he c).mp h) h'

/-- Null stream that exhausts the list, with small negative jumps. -/
def goodNull (ε : ℝ) (z : Fin R → ℝ) (L : ℕ) : Prop :=
  total z 0 R ≤ -(ε * L) ∧ ∀ j, -(ε ^ 2) ≤ z j

/-- Checks both the trajectory and its reported final candidate. -/
def passes (ε : ℝ) (z : Fin R → ℝ) (s : Fin R → Fin (L + 1))
    (c : Fin (L + 1)) : Prop :=
  (∀ t, legal ε z t.val (s t)) ∧ legal ε z R c

lemma passes_last (h : goodNull ε z L) :
    ∃ s, passes ε z s (Fin.last L) := by
  choose s hs using fun t : Fin R => legal_exists ε z t.val L
  exact ⟨s, hs, ⟨R, le_rfl, h.1⟩, fun e => (lt_irrefl L e).elim⟩

/-- In a good null stream, for each target candidate we can expose the signal
from its first crossing. If the signal survives, we have a passing trajectory,
reading the signal precisely when the candidate is the target.
-/
lemma passes_hit (hε : 0 < ε) (h : goodNull ε z L) (c : Fin L) :
    ∃ a : ℕ, ∀ y : Fin R → ℝ, survives y a (ε - ε ^ 2) →
      ∃ s, passes ε (fun j => if s j = c.castSucc then y j else z j) s c.castSucc := by
  classical
  let r : ℝ := -(ε * c.val)
  have hs : ∃ t ≤ R, total z 0 t ≤ r :=
    reached_mono hε c.isLt.le ⟨R, le_rfl, h.1⟩
  let a := Nat.find hs
  obtain ⟨ha, hc⟩ : a ≤ R ∧ total z 0 a ≤ r := Nat.find_spec hs
  have before {t} (ht : t < a) : r < total z 0 t :=
    lt_of_not_ge fun e => Nat.find_min hs ht ⟨ht.le.trans ha, e⟩
  have over : r - ε ^ 2 ≤ total z 0 a := by
    cases e : a with
    | zero =>
      rw [total_same]
      exact sub_nonpos.mpr ((neg_nonpos.mpr (by positivity)).trans (sq_nonneg _))
    | succ t =>
      have ht : t < a := by omega
      rw [total_succ z (ht.trans_le ha), sub_eq_add_neg]
      exact add_le_add (before ht).le (h.2 _)
  refine ⟨a, fun y hy => ?_⟩
  let x (j : Fin R) := if a ≤ j.val then y j else z j
  have xpre {t} (ht : t ≤ a) : total x 0 t = total z 0 t :=
    total_congr fun _ _ hj => ite_eq_right (hj.trans_le ht).not_ge
  have after {t} (ht : t ≤ R) (hat : a ≤ t) : legal ε x t c.castSucc := by
    refine ⟨⟨a, hat, (xpre le_rfl).trans_le hc⟩, fun _ e => ?_⟩
    obtain ⟨u, hu, he⟩ := e
    apply he.not_gt
    rw [Fin.val_castSucc, Nat.cast_add, Nat.cast_one, mul_add, mul_one, neg_add_rev, neg_add_eq_sub]
    change r - ε < _
    rcases lt_or_ge u a with hua | hua
    · rw [xpre hua.le]
      exact (sub_lt_self _ hε).trans (before hua)
    · have eq : total x a u = total y a u := total_congr fun _ hj _ => ite_eq_left hj
      rw [total_break x hua, xpre le_rfl, eq]
      linarith only [over, hy u (hu.trans ht) hua]
  choose s hs using fun t : Fin R => legal_exists ε x t.val L
  have e : (fun j => if s j = c.castSucc then y j else z j) = x := by
    funext j
    rcases lt_or_ge j.val a with hj | hj
    · have ne : s j ≠ c.castSucc := by
        intro hsj
        obtain ⟨u, hu, he⟩ := (hsj ▸ (hs j)).1
        rw [xpre (hu.trans hj.le)] at he
        exact (before (hu.trans_lt hj)).not_ge he
      rw [ite_eq_right ne]
      exact (ite_eq_right hj.not_ge).symm
    · rw [ite_eq_left (legal_unique hε (hs j) (after j.isLt.le hj))]
      exact (ite_eq_left hj).symm
  refine ⟨s, ?_⟩
  rw [e]
  exact ⟨hs, after le_rfl ha⟩

variable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → Fin R → ℝ}

@[fun_prop] lemma measurable_total (h : Measurable X) (a t : ℕ) :
    Measurable (fun ω => total (X ω) a t) := by
  unfold total
  fun_prop

@[fun_prop] lemma measurable_survives (h : Measurable X) (a : ℕ) (q : ℝ) :
    Measurable (fun ω => survives (X ω) a q) := by
  unfold survives
  fun_prop

@[fun_prop] lemma measurable_legal (h : Measurable X) (ε : ℝ) (t : ℕ) (c : Fin (L + 1)) :
    Measurable (fun ω => legal ε (X ω) t c) := by
  unfold legal reached
  fun_prop

@[fun_prop] lemma measurable_goodNull (h : Measurable X) (ε : ℝ) (L : ℕ) :
    Measurable (fun ω => goodNull ε (X ω) L) := by
  unfold goodNull
  fun_prop

@[fun_prop] lemma measurable_passes (h : Measurable X) (ε : ℝ)
    (s : Fin R → Fin (L + 1)) (c : Fin (L + 1)) :
    Measurable (fun ω => passes ε (X ω) s c) := by
  unfold passes
  fun_prop

end OAI.NumberTheory.Langlands.Search.Wald
