module

public import OAI.NumberTheory.RankCircuits.Aero.Batch

/-! # One sensor block -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


/-- Mesh spacing, depending on band and number of possible readings. -/
structure Mesh where
  gap : Band → ℕ → ℝ
  pos (b i) : 0 < gap b i

def Mesh.span (M : Mesh) (b : Band) (f : α → β) := M.gap b (Nat.card (Set.range f))

lemma Mesh.span_pos (M : Mesh) (b : Band) (f : α → β) : 0 < M.span b f := M.pos ..

def Mesh.step (M : Mesh) (z : Sensor K α) := M.span z.band z.read

lemma Mesh.step_pos (M : Mesh) (z : Sensor K α) : 0 < M.step z := M.pos ..


/-- Box selector for one sensor (plus index, minus index; or skip). -/
abbrev Pick (n : ℕ) := Option (Fin n × Fin n)

/-- Mesh point. -/
def cut (m : ℝ) (i : Fin n) : ℝ := m * (i.val + 1)

lemma cut_nn {m : ℝ} (h : 0 ≤ m) (i : Fin n) : 0 ≤ cut m i :=
  mul_nonneg h (by positivity)

lemma cut_le {m : ℝ} (h : 0 ≤ m) (i : Fin n) : cut m i ≤ m * n :=
  mul_le_mul_of_nonneg_left (by exact_mod_cast i.isLt) h


def cutP (m : ℝ) (o : Pick n) : ℝ := Option.elim o 0 (fun p => cut m p.1)

def cutM (m : ℝ) (o : Pick n) : ℝ := Option.elim o 0 (fun p => cut m p.2)


lemma cutP_nn {m : ℝ} (h : 0 ≤ m) (o : Pick n) : 0 ≤ cutP m o := by
  cases o; exact le_rfl; exact cut_nn h _

lemma cutP_le {m : ℝ} (h : 0 ≤ m) (o : Pick n) : cutP m o ≤ m * n := by
  cases o; exact mul_nonneg h (Nat.cast_nonneg _); exact cut_le h _

lemma cutM_nn {m : ℝ} (h : 0 ≤ m) (o : Pick n) : 0 ≤ cutM m o := by
  cases o; exact le_rfl; exact cut_nn h _

lemma cutM_le {m : ℝ} (h : 0 ≤ m) (o : Pick n) : cutM m o ≤ m * n := by
  cases o; exact mul_nonneg h (Nat.cast_nonneg _); exact cut_le h _

def units (o : Pick n) : ℝ := Option.elim o 0 (fun _ => n)

def tick (b : Band) (m : ℝ) (o : Pick n) : ℝ :=
  b.a * cutP m o + b.b * cutM m o

lemma tick_nn (b) {m : ℝ} (h : 0 ≤ m) (o : Pick n) : 0 ≤ tick b m o :=
  add_nonneg (mul_nonneg b.pos.le (cutP_nn h o)) (mul_nonneg b.pos'.le (cutM_nn h o))

def drift (t : ℝ) (b : Band) (m : ℝ) (o : Pick n) : ℝ :=
  units o * (Real.log t + Real.log (reach b)) + tick b m o / 2


/-- Nominal debit. -/
def debit (M : Mesh) (t : ℝ) (z : Sensor K α) (o : Pick n) : ℝ :=
  (z.plus-z.minus) * drift t z.band (M.step z) o

lemma debit_eq (M : Mesh) (t : ℝ) (z : Sensor K α) (o : Pick n) :
    debit M t z o = units o * ideal t z + z.size * tick z.band (M.step z) o := by
  unfold debit drift ideal Sensor.plus Sensor.minus
  ring


abbrev pair {R X Y : Type} (p q : R) : Layout R (X × Y) :=
  (Layout.atom p X).prod (.atom q Y)

def cell {R : Type} [CommSemiring R] (x : R) (j k : ℕ) := (j.choose k : R) * x ^ (j-k)

def brick {R : Type} [CommSemiring R] (x : Fin n → R) (j k : Fin n → ℕ) :=
  ∏ i, cell (x i) (j i) (k i)

@[simp] lemma brick_zero {R : Type} [CommSemiring R] (x : Fin n → R) :
    brick x 0 0 = 1 := by simp [brick,cell]

lemma map_brick {R T : Type} [CommSemiring R] [CommSemiring T] (f : R →+* T)
    (x : Fin n → R) (j k) : f (brick x j k) = brick (f ∘ x) j k := by simp [brick,cell]

def wave {R : Type} (P : Market R L) (p q : R) (r s : ℝ) (x : α → L) :
    Ledger P (Fin n → α) :=
  post P (pair p q) (fun (e : Batch n r × Batch n s) a => brick (x ∘ a) e.1 e.2)

@[simp] lemma wave_nil {R : Type} (P : Market R L) (p q : R) (x : α → L) :
    wave (n:=n) P p q 0 0 x = 0 := by
  rw [wave,← post_zero]
  let : Unique (Batch n 0 × Batch n 0) := ⟨⟨0⟩,fun _ => Subsingleton.elim ..⟩
  refine post_eq (Equiv.ofUnique ..) (fun _ _ _ _ => trivial) ?_
  intro e
  rw [Subsingleton.elim e (0,0)]
  ext; simp


def packet (P : Market S.Site L) (σ : K →+* L) (M : Mesh) (t : ℝ)
    (z : Sensor K α) (o : Pick n) : Ledger P (Fin n → α) :=
  wave P (S.core z.plus) (S.core z.minus)
    (cutP (M.step z) o * t) (cutM (M.step z) o * t) (fun a => σ (z.read a)) +
  coin (-debit M t z o)

@[simp] lemma packet_none (P : Market S.Site L) (σ : K →+* L) (M : Mesh) (t : ℝ)
    (z : Sensor K α) :
    packet (n:=n) P σ M t z none = 0 := by
  simp [packet,debit_eq,units,tick,cutP,cutM]


/-- Box ledgers for a configuration. -/
def boxes (P : Market S.Site L) (σ : K →+* L) (M : Mesh) (n : ℕ) (t : ℝ) :
    Config S K α →+ Set (Ledger P (Fin n → α)) where
  toFun x :=
    {repeatBy (Fin n) (notes P x)} +
      (x.sensors.map fun z => Set.range (packet P σ M t z)).sum
  map_zero' := by simp; rfl
  map_add' := by
    intros; simp only [map_add, sensors_add,Multiset.map_add,Multiset.sum_add]
    rw [add_add_add_comm,Set.singleton_add_singleton]


variable {P : Market S.Site L} {σ : K →+* L} {M : Mesh} {t : ℝ}

@[simp] lemma boxes_sensor (z : Sensor K α) :
    boxes P σ M n t (sensor z) = Set.range (packet P σ M t z) := by simp [boxes]

variable [Finite α] [Nonempty α]

@[simp] lemma boxes_record {B : Type} (p : S.Site) (f : α → B) :
    boxes P σ M n t (record p f) = {repeatBy (Fin n) (stamp P p f)} := by simp [boxes]

lemma boxes_finite (x : Config S K α) :
    (boxes P σ M n t x).Finite := by
  induction x using Config.induction_on
  case add h g => rw [map_add]; exact h.add g
  case zero => rw [map_zero]; exact Set.finite_singleton _
  case mask => rw [boxes_sensor]; exact Set.finite_range _
  case record => rw [boxes_record]; exact Set.finite_singleton _

lemma base_mem_boxes (x : Config S K α) :
    repeatBy (Fin n) (notes P x) ∈ boxes P σ M n t x := by
  induction x using Config.induction_on
  case add h g =>
    rw [map_add,map_add,map_add]
    exact Set.add_mem_add h g
  case mask => rw [notes_sensor,map_zero,boxes_sensor]; exact ⟨_,packet_none ..⟩
  all_goals simp
