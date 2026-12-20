module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Weighted ultralimit bookkeeping

`Reads`, `Bound`, `score` on families of real numbers, obtained by grouping
indices into finite rows, taking weighted sums over each row, and limiting
along an ultrafilter.
-/

@[expose] public section
noncomputable section

open Filter Topology
namespace OAI.NumberTheory.ShaFiniteness

structure ScoreScale (I : Type) where
  ultra : Ultrafilter ℕ
  round : I → ℕ
  row : ℕ → Finset I
  mem_row {i n} : i ∈ row n ↔ round i = n
  wt : I → ℝ
  pos (i) : 0 < wt i

namespace ScoreScale

variable {I : Type} (s : ScoreScale I)

def Free : Prop := (s.ultra : Filter ℕ) ≤ atTop

theorem nonneg (i) : 0 ≤ s.wt i := (s.pos i).le

/-- Weighted total on one row. -/
def total (x : I → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ s.row n, s.wt i * x i

def Reads (x : I → ℝ) (a : ℝ) : Prop :=
  Tendsto (s.total x) s.ultra (𝓝 a)

def Bound (x : I → ℝ) : Prop :=
  ∃ C, ∀ᶠ n in s.ultra, |s.total x n| ≤ C

def score (x : I → ℝ) : ℝ :=
  limUnder s.ultra (s.total x)

/-- Eventually on all rows. (May be bottom if rows often empty.) -/
def filter : Filter I where
  sets := {u | ∀ᶠ n in s.ultra, ∀ i ∈ s.row n, i ∈ u}
  univ_sets := Eventually.of_forall fun _ _ _ => Set.mem_univ _
  sets_of_superset h h' := Eventually.mono h fun _ a i hi => h' (a i hi)
  inter_sets h k := Eventually.mono (Eventually.and h k) fun _ a i hi => ⟨a.1 i hi, a.2 i hi⟩

theorem eventually {p : I → Prop} : (∀ᶠ i in s.filter, p i) ↔
    (∀ᶠ n in s.ultra, ∀ i ∈ s.row n, p i) := Iff.rfl

theorem tendsto_round : Tendsto s.round s.filter s.ultra := by
  intro t ht
  change ∀ᶠ i in s.filter, s.round i ∈ t
  exact s.eventually.mpr (Eventually.mono ht fun n hn i hi => (s.mem_row.mp hi).symm ▸ hn)

variable {x y z : I → ℝ} {a b : ℝ}

theorem total_mono (n : ℕ) (h : ∀ i ∈ s.row n, x i ≤ y i) :
    s.total x n ≤ s.total y n :=
  Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (s.nonneg i)

theorem total_eventually_mono (h : ∀ᶠ i in s.filter, x i ≤ y i) :
    ∀ᶠ n in s.ultra, s.total x n ≤ s.total y n :=
  (s.eventually.mp h).mono (s.total_mono)

@[simp] theorem total_zero (n) : s.total (fun _ => 0) n = 0 := by simp [total]

theorem total_add (x y : I → ℝ) (n) :
    s.total (fun i => x i + y i) n = s.total x n + s.total y n := by
  simp [total, mul_add, Finset.sum_add_distrib]

theorem total_neg (x : I → ℝ) (n) :
    s.total (fun i => - x i) n = - s.total x n := by
  simp [total]

theorem total_sub (x y : I → ℝ) (n) :
    s.total (fun i => x i - y i) n = s.total x n - s.total y n := by
  simp [sub_eq_add_neg, total_add, total_neg]

theorem total_const_mul (r : ℝ) (x : I → ℝ) (n) :
    s.total (fun i => r * x i) n = r * s.total x n := by
  simp only [total, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem total_nonneg (n : ℕ) (h : ∀ i ∈ s.row n, 0 ≤ x i) :
    0 ≤ s.total x n := (s.total_zero n).symm.le.trans (s.total_mono n h)

theorem reads_zero : s.Reads (fun _ => 0) 0 :=
  tendsto_const_nhds.congr fun n => (s.total_zero n).symm

variable {s}

theorem Reads.tendsto (h : s.Reads x a) : Tendsto (s.total x) s.ultra (𝓝 a) := h

theorem Reads.unique (h : s.Reads x a) (k : s.Reads x b) : a = b :=
  tendsto_nhds_unique h k

theorem Reads.score (h : s.Reads x a) : s.score x = a :=
  h.tendsto.limUnder_eq

theorem Reads.le' (hx : s.Reads x a) (hy : s.Reads y b)
    (h : ∀ᶠ i in s.filter, x i ≤ y i) : a ≤ b :=
  le_of_tendsto_of_tendsto hx hy (s.total_eventually_mono h)

theorem Reads.le (hx : s.Reads x a) (hy : s.Reads y b)
    (h : ∀ i, x i ≤ y i) : a ≤ b := hx.le' hy (Eventually.of_forall h)

theorem Reads.nonneg (hx : s.Reads x a) (h : ∀ i, 0 ≤ x i) : 0 ≤ a :=
  s.reads_zero.le hx h

theorem Reads.congr' (hx : s.Reads x a) (h : ∀ᶠ i in s.filter, x i = y i) :
    s.Reads y a := by
  refine hx.tendsto.congr' ?_
  filter_upwards [s.eventually.mp h] with n hn
  exact Finset.sum_congr rfl fun i hi => congrArg _ (hn i hi)

theorem Reads.congr (hx : s.Reads x a) (h : ∀ i, x i = y i) : s.Reads y a :=
  hx.congr' (Eventually.of_forall h)

theorem Reads.add (hx : s.Reads x a) (hy : s.Reads y b) :
    s.Reads (fun i => x i + y i) (a + b) :=
  (hx.tendsto.add hy.tendsto).congr fun n => (s.total_add x y n).symm

theorem Reads.neg (hx : s.Reads x a) : s.Reads (fun i => - x i) (-a) :=
  hx.tendsto.neg.congr fun n => (s.total_neg x n).symm

theorem Reads.sub (hx : s.Reads x a) (hy : s.Reads y b) :
    s.Reads (fun i => x i - y i) (a - b) :=
  (hx.tendsto.sub hy.tendsto).congr fun n => (s.total_sub x y n).symm

theorem Reads.const_mul (hx : s.Reads x a) (r : ℝ) :
    s.Reads (fun i => r * x i) (r * a) :=
  (hx.tendsto.const_mul r).congr fun n => (s.total_const_mul r x n).symm

theorem Reads.mul_const (hx : s.Reads x a) (r : ℝ) :
    s.Reads (fun i => x i * r) (a * r) := by
  simp_rw [mul_comm _ r]
  exact hx.const_mul r

theorem Reads.sum {κ : Type*} {u : κ → I → ℝ} {c : κ → ℝ} {t : Finset κ}
    (h : ∀ j ∈ t, s.Reads (u j) (c j)) :
    s.Reads (fun i => ∑ j ∈ t, u j i) (∑ j ∈ t, c j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using s.reads_zero
  | insert j t hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem Reads.bound (hx : s.Reads x a) : s.Bound x :=
  ⟨|a| + 1, hx.tendsto.abs.eventually (ge_mem_nhds (lt_add_one _))⟩

theorem Bound.reads (hx : s.Bound x) : s.Reads x (s.score x) := by
  obtain ⟨M, hM⟩ := hx
  have h : ((s.ultra.map (s.total x)) : Filter ℝ) ≤ 𝓟 (Set.Icc (-M) M) :=
    le_principal_iff.mpr (without_expected_type hM.mono fun _ => abs_le.mp)
  obtain ⟨a, _, ha⟩ := isCompact_Icc.ultrafilter_le_nhds _ h
  change s.Reads x a at ha
  rwa [ha.score]

theorem bound_zero (s : ScoreScale I) : s.Bound (fun _ => 0) := s.reads_zero.bound

theorem Bound.add (hx : s.Bound x) (hy : s.Bound y) : s.Bound (fun i => x i + y i) :=
  (hx.reads.add hy.reads).bound

theorem Bound.neg (hx : s.Bound x) : s.Bound (fun i => - x i) := hx.reads.neg.bound

theorem Bound.sub (hx : s.Bound x) (hy : s.Bound y) : s.Bound (fun i => x i - y i) :=
  (hx.reads.sub hy.reads).bound

theorem Bound.const_mul (hx : s.Bound x) (r : ℝ) : s.Bound (fun i => r * x i) :=
  (hx.reads.const_mul r).bound

theorem Bound.mul_const (hx : s.Bound x) (r : ℝ) : s.Bound (fun i => x i * r) :=
  (hx.reads.mul_const r).bound

theorem Bound.sum {κ : Type*} {u : κ → I → ℝ} {t : Finset κ}
    (h : ∀ j ∈ t, s.Bound (u j)) :
    s.Bound (fun i => ∑ j ∈ t, u j i) :=
  (Reads.sum (fun j hj => (h j hj).reads)).bound

theorem Bound.congr' (hx : s.Bound x) (h : ∀ᶠ i in s.filter, x i = y i) :
    s.Bound y := (hx.reads.congr' h).bound

theorem Bound.congr (hx : s.Bound x) (h : ∀ i, x i = y i) :
    s.Bound y := (hx.reads.congr h).bound

theorem Bound.between' (hx : s.Bound x) (hz : s.Bound z)
    (h : ∀ᶠ i in s.filter, x i ≤ y i) (k : ∀ᶠ i in s.filter, y i ≤ z i) :
    s.Bound y := by
  obtain ⟨M,hM⟩ := hx
  obtain ⟨N,hN⟩ := hz
  refine ⟨max M N, ?_⟩
  filter_upwards [hM, hN, s.total_eventually_mono h, s.total_eventually_mono k]
    with i h1 h2 h3 h4
  exact abs_le.mpr ⟨(abs_le.mp (h1.trans (le_max_left M N))).1.trans h3,
    h4.trans (abs_le.mp (h2.trans (le_max_right M N))).2⟩

theorem Bound.between (hx : s.Bound x) (hz : s.Bound z)
    (h : ∀ i, x i ≤ y i) (k : ∀ i, y i ≤ z i) :
    s.Bound y := hx.between' hz (Eventually.of_forall h) (Eventually.of_forall k)

theorem Bound.mono (hx : s.Bound x) (h : ∀ i, 0 ≤ y i) (k : ∀ i, y i ≤ x i) :
    s.Bound y := s.bound_zero.between hx h k

/-- One index per row, unit weights. -/
def seq (u : Ultrafilter ℕ) : ScoreScale ℕ where
  ultra := u
  round := id
  row n := {n}
  mem_row := Finset.mem_singleton
  wt _ := 1
  pos _ := one_pos

@[simp] theorem total_seq (u) (v : ℕ → ℝ) (n) : (seq u).total v n = v n := by
  simp [total, seq]

theorem reads_seq {u} {v : ℕ → ℝ} :
    (seq u).Reads v a ↔ Tendsto v u (𝓝 a) := by
  unfold Reads
  rw [show _ = v from funext (total_seq u v)]
  rfl

@[simp] theorem filter_seq (u) : (seq u).filter = u := by
  ext
  simp [← eventually_mem_set, eventually, seq]

/-- Singleton scale (for strictification in lieu of an ultrapower). -/
def single : ScoreScale Unit where
  ultra := pure 0
  round _ := 0
  row n := if 0 = n then {()} else ∅
  mem_row := by intro _ _; split <;> simp_all
  wt _ := 1
  pos _ := one_pos

theorem reads_single' (v : Unit → ℝ) : single.Reads v (v ()) := by
  change Tendsto _ (pure 0) _
  have : single.total v 0 = v () := by simp [total, single]
  rw [← this, tendsto_pure_left]
  exact pure_le_nhds _

@[simp] theorem reads_single {v : Unit → ℝ} : single.Reads v a ↔ v () = a :=
  ⟨(reads_single' v).unique, fun h => h ▸ reads_single' v⟩

@[simp] theorem bound_single (v : Unit → ℝ) : single.Bound v := (reads_single' v).bound

@[simp] theorem score_single (v : Unit → ℝ) : single.score v = v () := (reads_single' v).score

end ScoreScale
end OAI.NumberTheory.ShaFiniteness
