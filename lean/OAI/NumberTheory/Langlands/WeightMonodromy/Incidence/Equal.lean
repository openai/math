module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Mesh

/-!
# Equal mesh
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

namespace Seg

variable (I : Seg) {n : ℕ}

/-- Any strictly increasing boundaries beginning and ending at the endpoints
give a partition. -/
theorem partition_of_marks (f : ℕ → ℝ) (hf : StrictMono f)
    (hlo : f 0 = I.lo) (hhi : f n = I.hi) :
    I.Partition (fun i : Fin n => ⟨f i, f (i + 1 : ℕ)⟩) where
  pos i := hf (Nat.lt_succ_self _)
  le i := ⟨hlo ▸ hf.monotone (Nat.zero_le _), hhi ▸ hf.monotone i.isLt⟩
  cover {s} hs := by
    have hlo' : f 0 ≤ s := hlo.symm ▸ hs.1
    have hhi' : s < f n := hhi.symm ▸ hs.2
    have h : ∃ i, s < f i := ⟨n, hhi'⟩
    have hs' := Nat.find_spec h
    have hle := Nat.find_min' h hhi'
    cases he : Nat.find h with
    | zero =>
      rw [he] at hs'
      exact (hs'.not_ge hlo').elim
    | succ i =>
      have hlow : f i ≤ s :=
        not_lt.mp (Nat.find_min h (show i < Nat.find h by rw [he]; exact Nat.lt_succ_self _))
      rw [he] at hs' hle
      exact ⟨⟨i, hle⟩, hlow, hs'⟩
  unique := by
    rintro i j ⟨s, hi, hj⟩
    exact Fin.ext (Nat.le_antisymm
      (Nat.le_of_lt_succ <| hf.lt_iff_lt.mp (hi.1.trans_lt hj.2))
      (Nat.le_of_lt_succ <| hf.lt_iff_lt.mp (hj.1.trans_lt hi.2)))

/-- Split a segment into n equal segments. -/
def splitN (n : ℕ) (i : Fin n) : Seg :=
  let mark (j : ℕ) := I.lo + I.span / n * j
  ⟨mark i, mark (i + 1 : ℕ)⟩

theorem partition_splitN (h : I.Pos) (hn : 0 < n) : I.Partition (I.splitN n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply I.partition_of_marks (fun j => I.lo + I.span / n * j)
  · intro i j hij
    exact add_lt_add_right (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij)
      (div_pos (sub_pos.mpr h) hn')) _
  · simp
  · rw [div_mul_cancel₀ _ hn'.ne']
    simp [span]

@[simp]
theorem span_splitN (i : Fin n) : (I.splitN n i).span = I.span / n := by
  simp [span, splitN, mul_add]

theorem shift_splitN (i : Fin n) (t : ℝ) :
    (I.splitN n i).shift t = (I.shift t).splitN n i := by
  ext <;> simp [splitN, shift, span] <;> abel

end Seg

namespace Side

variable {L : Type*} (Q : Side L) {n : ℕ}

def splitN (n : ℕ) : Meshed L (Fin n) := ⟨Q, Q.I.splitN n⟩

theorem good_splitN (h : Q.Good) (hn : 0 < n) : (Q.splitN n).Good :=
  ⟨h, Q.I.partition_splitN h.pos hn⟩

theorem fine_splitN {η : ℝ} (h : Q.I.span / n ≤ η) : (Q.splitN n).Fine η := by
  intro i
  simpa only [splitN, Seg.span_splitN]

end Side

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
