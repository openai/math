module

public import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Shape
public import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Plan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# Final and intermediate temperatures
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MeterTree

variable {T : MeterTree}

variable (D E : T.Dial) (c : ℝ)

lemma spark_add (i) : spark (D+E) i = spark D i + spark E i := by
  unfold spark; split <;> simp

lemma spark_smul (i) : spark (c • D) i = c * spark D i := by
  unfold spark; split <;> simp

lemma atCarry_add (l w) :
    atCarry (D+E) l w = atCarry D l w + atCarry E l w := by
  induction w with
  | nil => exact spark_add ..
  | cons j w ih =>
    cases j
    · exact ih
    · simp only [atCarry, ih]
      split
      · exact add_add_add_comm ..
      · simp

lemma atCarry_smul (l w) :
    atCarry (c • D) l w = c * atCarry D l w := by
  induction w with
  | nil => exact spark_smul ..
  | cons j w ih =>
    cases j
    · exact ih
    · simp only [atCarry, ih, mul_add]
      split <;> simp

lemma preheat_add (q) : preheat (D+E) q = preheat D q + preheat E q := by
  cases q <;> simp [preheat, spark_add, atCarry_add]
  abel

lemma preheat_smul (q) : preheat (c • D) q = c * preheat D q := by
  cases q <;> simp [preheat, spark_smul, atCarry_smul, mul_sub]

lemma temp_add : temp (D+E) = temp D + temp E := by
  funext i
  simp only [Pi.add_apply, temp, startTemp, preheat_add, spark_add]
  cases feed i <;> simp <;> abel

lemma temp_smul : temp (c • D) = c • temp D := by
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, temp, startTemp, preheat_smul, spark_smul, mul_add]
  cases feed i <;> simp

lemma temp_sub : temp (D-E) = temp D - temp E := by
  simpa [sub_eq_add_neg] using
    (temp_add D ((-1:ℝ) • E)).trans (congrArg _ (temp_smul E (-1)))

lemma Edge.startTemp_dst (e : T.Edge) :
    startTemp D e.dst = atCarry D e.lane e.path := by
  simp [startTemp, preheat, Edge.dst]

lemma Edge.temp_dst (e : T.Edge) :
    temp D e.dst = atCarry D e.lane e.path + D.1 e := by
  simp [temp, e.startTemp_dst]

lemma temp_carry (l : T.Lane) (w : T.Path) (hw : w.length ≤ T.N) :
    temp D (T.carry l w) = atCarry D l w := by
  induction w with
  | nil => simp [temp, startTemp, preheat, atCarry]
  | cons j w ih =>
    have h : w.length < T.N := hw
    cases j
    · exact ih h.le
    · rw [carry_some _ _ _ h, Edge.temp_dst, atCarry, dite_eq_left h]

lemma Edge.temp_src (e : T.Edge) :
    temp D e.src = atCarry D e.lane e.path :=
  temp_carry _ _ _ e.short.le

lemma Edge.temp_dst_sub (e : T.Edge) :
    temp D e.dst - temp D e.src = D.1 e := by
  rw [e.temp_dst, e.temp_src, add_sub_cancel_left]

lemma mask_full (x : T.Row → ℝ) : mask T.N x = x :=
  funext fun _ => ite_eq_left (level_le _)

variable {D}

/-- Gaps are nonnegative, and root normal gap dominates all normal gaps.
These suffice for nonnegativity of final temperatures. -/
structure Warm (D : T.Dial) (L : ℕ) : Prop where
  edge (e : T.Edge) (he : e.path.length < L) : 0 ≤ D.1 e
  normal (q : T.Pool) : 0 ≤ D.2 q ∧ D.2 q ≤ D.2 none

namespace Warm

variable {L : ℕ} (h : Warm D L)
include h

lemma spark_bounds (i : T.Row) : 0 ≤ spark D i ∧ spark D i ≤ D.2 none := by
  unfold spark
  split
  · exact h.normal _
  · exact ⟨le_rfl, (h.normal _).1⟩

lemma spark_le_carry (q : T.Pool) (l : T.Lane) (w : T.Path)
    (hw : w.length ≤ L) :
    spark D (q, l) ≤ atCarry D l w := by
  induction w with
  | nil =>
    simp only [atCarry, spark]
    split
    · exact (h.normal _).2
    · exact le_rfl
  | cons j w ih =>
    have h' : w.length < L := hw
    specialize ih h'.le
    cases j
    · exact ih
    · rw [atCarry]
      apply ih.trans (le_add_of_nonneg_right _)
      split
      · exact h.edge _ h'
      · exact le_rfl

lemma preheat_nonneg (q : T.Pool) (hq : T.level q ≤ L) : 0 ≤ preheat D q := by
  cases q with
  | none => exact le_rfl
  | some e =>
    have h' : e.path.length < L := hq
    exact sub_nonneg.mpr (h.spark_le_carry (some e) e.lane e.path h'.le)

lemma temp_nonneg (i : T.Row) (hi : T.level i.1 ≤ L) : 0 ≤ temp D i := by
  unfold temp startTemp
  refine add_nonneg (add_nonneg (h.preheat_nonneg _ hi) (h.spark_bounds i).1) ?_
  cases hf : feed i
  · exact le_rfl
  · obtain rfl := feed_eq_some.mp hf
    exact h.edge _ hi

end Warm

namespace Fits

variable {R : Reserve} {L : ℕ} (h : Fits D R L)
include h

lemma need_pos (q : T.Pool) (hq : T.level q ≤ L) : 0 < need R q := by
  cases q
  · exact h.pos 0 (Nat.zero_le _)
  · exact h.pos _ (le_of_lt hq)

lemma edge_pos (e : T.Edge) (he : e.path.length < L) : 0 < D.1 e :=
  lt_of_lt_of_le (add_pos_of_nonneg_of_pos (h.nonneg _ he) (h.pos _ he)) (h.low e he)

lemma warm : Warm D L :=
  ⟨fun e he => (h.edge_pos e he).le, h.normal⟩

lemma carry_le (l : T.Lane) (j : Fin T.B) (w : T.Path) (hw : w.length ≤ L) :
    atCarry D l w + R.cap w.length ≤ D.2 none + R.cap 0 := by
  induction w with
  | nil => exact add_le_add_left (h.warm.spark_bounds _).2 _
  | cons i w ih =>
    have h' : w.length < L := hw
    have hw' := h'.trans_le h.le
    apply le_trans _ (ih h'.le)
    cases i with
    | none =>
      have hs := h.high ⟨l, w, hw', j⟩ h'
      exact add_le_add_right ((le_add_of_nonneg_left (h.warm.edge _ h')).trans hs) _
    | some i =>
      rw [atCarry, dite_eq_left hw', add_assoc]
      exact add_le_add_right (h.high _ h') _

lemma temp_bounds (i : T.Row) (hi : T.level i.1 ≤ L) :
    0 ≤ temp D i ∧ temp D i ≤ 2 * D.2 none + R.cap 0 := by
  refine ⟨h.warm.temp_nonneg i hi, ?_⟩
  have h0 := h.pos 0 (Nat.zero_le _)
  have hn := (h.normal none).1
  have hs := (h.warm.spark_bounds i).2
  cases hf : feed i with
  | some e =>
    obtain rfl := feed_eq_some.mp hf
    have he : e.path.length < L := hi
    rw [e.temp_dst]
    linarith [h.carry_le e.lane e.slot e.path he.le, h.high e he, h.pos _ he]
  | none =>
    simp only [temp, hf, add_zero, startTemp]
    suffices preheat D i.1 ≤ D.2 none + R.cap 0 by linarith
    rcases i with ⟨_|e, _⟩
    · exact add_nonneg hn h0.le
    · have he : e.path.length < L := hi
      apply le_trans _ (h.carry_le e.lane e.slot e.path he.le)
      exact (sub_le_self _ (h.warm.spark_bounds e.dst).1).trans
        (le_add_of_nonneg_right (h.pos _ he.le).le)

end Fits

/-- Same normal gaps; suppress insertion gaps at and beyond depth n. -/
def narrow (D : T.Dial) (n : ℕ) : T.Dial :=
  (fun e => if e.path.length < n then D.1 e else 0, D.2)

lemma narrow_temp_bounds {L : ℕ} (h : Warm D L) (n : ℕ) (i : T.Row) (hi : T.level i.1 ≤ L) :
    0 ≤ temp (narrow D n) i ∧ temp (narrow D n) i ≤ temp D i := by
  have hw : Warm (narrow D n) L := by
    refine ⟨?_, h.normal⟩
    intro e he
    dsimp only [narrow]
    split
    · exact h.edge e he
    · exact le_rfl
  have hw' : Warm (D - narrow D n) L := by
    refine ⟨?_, by simp [narrow]⟩
    intro e he
    simp only [narrow, Prod.fst_sub, Pi.sub_apply, sub_nonneg]
    split
    · exact le_rfl
    · exact h.edge e he
  have h' := hw'.temp_nonneg i hi
  rw [temp_sub, Pi.sub_apply] at h'
  exact ⟨hw.temp_nonneg i hi, sub_nonneg.mp h'⟩

end OAI.NumberTheory.Langlands.LatticeModifications.MeterTree

