module

public import OAI.NumberTheory.Transcendence.Geo.Log.Weight
public import OAI.NumberTheory.Transcendence.Deep.Frob.Free
public import Mathlib.Data.Finset.Sort

/-! # Word description of weights using free charts -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Diff

open Prelog

variable {A : Type*} [CommRing A] {P : Prelog A} (D : Diff P)
variable {ι : Type*} (z : ι → P.M)

def word (l : List ι) : D.Forms := (l.map (D.Dlog ∘ z)).prod

@[simp] lemma word_nil : D.word z [] = 1 := rfl

@[simp] lemma word_cons (j l) : D.word z (j :: l) = D.Dlog (z j) * D.word z l := rfl

lemma word_mem (l) : D.word z l ∈ D.cdga.deg l.length := by
  induction l with
  | nil => exact D.cdga.one_mem
  | cons j l ih =>
    rw [List.length_cons]
    exact D.cdga.mul_mem_of_add_eq (by omega) (D.Dlog_mem (z j)) ih

lemma word_weight (l) : D.Weight l.length (D.word z l) :=
  D.weight_mem (D.word_mem ..)

lemma d_word (l) : D.cdga.d (D.word z l) = 0 := by
  induction l with
  | nil => exact D.cdga.d_one
  | cons j l ih => simp [CDGA.d_mul, ih]

variable {D}
variable {m n : ℤ} {a b : D.Forms}

lemma Weight.mul_zero_weight (ha : D.Weight m a) (hb : D.Weight 0 b) :
    D.Weight m (a * b) := (ha.mul hb).mono (add_zero _).le

lemma Weight.Dlog_unit {j : P.M} (h : IsUnit (P.α j)) :
    D.Weight 0 (D.Dlog j) := by
  obtain ⟨u, e⟩ := h
  have t : D.Dlog j = D.of (u⁻¹).val * D.Dx (P.α j) := by
    rw [D.Dx_α, ← e, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  rw [t]
  exact .of_mul _ (.Dx _ le_rfl)

variable (D)

/-- Independence of local equation up to lower weight. -/
lemma word_congr (z' : ι → P.M) (l : List ι)
    (h : ∀ i ∈ l, ∃ u, IsUnit (P.α u) ∧ z i = u * z' i) :
    D.Weight (l.length-1) (D.word z l - D.word z' l) := by
  induction l with
  | nil => rw [word_nil, word_nil, sub_self]; exact .zero
  | cons j l ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨u, hu, e⟩ := h.1
    rw [List.length_cons, word_cons, word_cons, e, Dlog_mul, add_mul, add_sub_assoc, ← mul_sub]
    exact .add (((Weight.Dlog_unit hu).mul (D.word_weight ..)).mono (by omega))
      (.Dlog_mul _ ((ih h.2).mono (by omega)))

lemma α_word {j : ι} {l : List ι} (h : j ∈ l) :
    D.Weight (l.length-1) (D.of (P.α (z j)) * D.word z l) := by
  induction l with
  | nil => cases h
  | cons k l ih =>
    rw [List.length_cons, word_cons, ← mul_assoc]
    rcases List.mem_cons.mp h with rfl|h
    · rw [← Dx_α]
      exact .Dx_mul _ ((D.word_weight ..).mono (by omega))
    · rw [D.of_comm, mul_assoc]
      exact .Dlog_mul _ ((ih h).mono (by omega))

lemma span_word {l : List ι} {a : A}
    (h : a ∈ Ideal.span {b | ∃ i ∈ l, P.α (z i) = b}) :
    D.Weight (l.length-1) (D.word z l * D.of a) := by
  rw [← D.of_comm]
  induction h using Submodule.span_induction with
  | mem a h => obtain ⟨i, hi, rfl⟩ := h; exact D.α_word z hi
  | zero => rw [map_zero, zero_mul]; exact .zero
  | add _ _ _ _ ha hb => rw [map_add, add_mul]; exact ha.add hb
  | smul _ _ _ ha => rw [smul_eq_mul, map_mul, mul_assoc]; exact .of_mul _ ha

variable {D}

lemma Weight.sign (ha : D.Weight m a) : D.Weight m (D.cdga.sign a) := by
  induction ha with
  | zero => rw [map_zero]; exact .zero
  | add _ _ ha hb => rw [map_add]; exact ha.add hb
  | one h => rw [map_one]; exact .one h
  | of_mul _ _ ha => rw [map_mul, sign_of]; exact .of_mul _ ha
  | Dx_mul _ _ ha => rw [map_mul, sign_Dx, neg_mul]; exact .neg (.Dx_mul _ ha)
  | Dlog_mul _ _ ha => rw [map_mul, sign_Dlog, neg_mul]; exact .neg (.Dlog_mul _ ha)

lemma word_move {a : D.Forms} (ha : D.Weight 0 a) (l) :
    ∃ b, D.Weight 0 b ∧ D.word z l * a = b * D.word z l := by
  rcases Int.even_or_odd (l.length : ℤ) with e|e
  · exact ⟨a, ha, D.cdga.comm_even e (D.word_mem ..) a⟩
  · exact ⟨_, ha.sign, D.cdga.comm_odd e (D.word_mem ..) a⟩

lemma move_word {a : D.Forms} (ha : D.Weight 0 a) (l) :
    ∃ b, D.Weight 0 b ∧ a * D.word z l = D.word z l * b := by
  rcases Int.even_or_odd (l.length : ℤ) with e|e
  · exact ⟨a, ha, (D.cdga.comm_even e (D.word_mem ..) a).symm⟩
  · exact ⟨_, ha.sign, by rw [D.cdga.comm_odd e (D.word_mem ..), GA.sign_sign]⟩

lemma Weight.word_d_right {l} (ha : D.Weight m (D.word z l * a)) :
    D.Weight m (D.word z l * D.cdga.d a) := by
  have h := ha.d
  rw [CDGA.d_mul, d_word, zero_mul, zero_add] at h
  rcases Int.even_or_odd (l.length : ℤ) with e|e
  · rwa [D.cdga.sign_even e (D.word_mem ..)] at h
  · rw [D.cdga.sign_odd e (D.word_mem ..), neg_mul] at h
    simpa only [neg_neg] using h.neg

inductive WordSpan (D : Diff P) (z : ι → P.M) (m : ℤ) : D.Forms → Prop
  | zero : WordSpan D z m 0
  | add {x y} : WordSpan D z m x → WordSpan D z m y → WordSpan D z m (x + y)
  | single (l : List ι) {b} : l.length ≤ m → D.Weight 0 b → WordSpan D z m (D.word z l * b)

namespace WordSpan

variable {z}

lemma mul_left (ha : D.Weight 0 a) (hb : D.WordSpan z m b) (h : m ≤ n) :
    D.WordSpan z n (a * b) := by
  induction hb with
  | zero => rw [mul_zero]; exact .zero
  | add _ _ x y => rw [mul_add]; exact .add x y
  | single l hl hw =>
    obtain ⟨_, hc, e⟩ := move_word z ha l
    rw [← mul_assoc, e, mul_assoc]
    exact .single _ (hl.trans h) (hc.mul_zero_weight hw)

lemma gen (i) (hb : D.WordSpan z (m-1) b) :
    D.WordSpan z m (D.Dlog (z i) * b) := by
  induction hb with
  | zero => rw [mul_zero]; exact .zero
  | add _ _ x y => rw [mul_add]; exact .add x y
  | single l hl hw =>
    rw [← mul_assoc, ← word_cons]
    exact .single _ (by rw [List.length_cons]; omega) hw

lemma of_weight (hp : P.IsLog) (hz : P.IsFreeChart z) (ha : D.Weight m a) :
    D.WordSpan z m a := by
  induction ha with
  | zero => exact .zero
  | add _ _ x y => exact .add x y
  | one h =>
    rw [← one_mul (1 : D.Forms)]
    exact .single [] h (.one le_rfl)
  | of_mul _ _ x => exact mul_left (.of _ le_rfl) x le_rfl
  | Dx_mul _ _ x => exact mul_left (.Dx _ le_rfl) x le_rfl
  | Dlog_mul j _ x =>
    obtain ⟨n, u, rfl⟩ := hz.strict.surj hp j
    rw [Dlog_mul, add_mul]
    refine .add ?_ (mul_left (.Dlog_unit (by simp)) x (by omega))
    induction n using FreeM.induction with
    | one => exact mul_left (.Dlog_unit (by simp)) x (by omega)
    | gen => rw [freeChart_gen]; exact gen _ x
    | mul _ _ y z => rw [map_mul, Dlog_mul, add_mul]; exact .add y z

end WordSpan

variable (D)

lemma word_swap (i j l) : D.word z (i::j::l) = -D.word z (j::i::l) := by
  simp only [word_cons]
  rw [← mul_assoc, D.cdga.comm_deg_one (D.Dlog_mem _), sign_Dlog, neg_mul, neg_mul, mul_assoc]

lemma word_perm {l l' : List ι} (h : l.Perm l') :
    D.word z l = D.word z l' ∨ D.word z l = -D.word z l' := by
  induction h with
  | nil => exact .inl rfl
  | cons _ _ h => rcases h with e|e <;> simp [e]
  | swap => exact .inr (D.word_swap ..)
  | trans _ _ h k => rcases h with h|h <;> rcases k with k|k <;> simp [h, k]

lemma word_duplicate {i} {l} (hi : i ∈ l) : D.word z (i::l) = 0 := by
  induction l with
  | nil => cases hi
  | cons j l ih =>
    rcases List.mem_cons.mp hi with rfl|hi
    · rw [word_cons, word_cons, ← mul_assoc, D.cdga.mul_self_odd odd_one (D.Dlog_mem _), zero_mul]
    · rw [word_swap, word_cons, ih hi, mul_zero, neg_zero]

lemma word_nodup {l} (hne : D.word z l ≠ 0) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons i l ih =>
    refine List.nodup_cons.mpr ⟨fun h => hne (D.word_duplicate z h), ih (fun h => hne ?_)⟩
    rw [word_cons, h, mul_zero]

variable {D z}

lemma weight_induction [LinearOrder ι] (hp : P.IsLog) (hz : P.IsFreeChart z)
    (ha : D.Weight m a) (p : D.Forms → Prop)
    (lower : ∀ x, D.Weight (m-1) x → p x)
    (add : ∀ x y, D.Weight m x → D.Weight m y → p x → p y → p (x+y))
    (single : ∀ t : Finset ι, t.card = m → ∀ b, D.Weight 0 b →
      p (D.word z (t.sort (· ≤ ·)) * b)) : p a := by
  suffices (D.Weight m a ∧ p a) from this.2
  have h := WordSpan.of_weight hp hz ha
  clear ha
  induction h with
  | zero => exact ⟨.zero, lower _ .zero⟩
  | add _ _ x y => exact ⟨.add x.1 y.1, add _ _ x.1 y.1 x.2 y.2⟩
  | @single l b hl hw =>
    have wt := (D.word_weight z l).mul_zero_weight hw
    refine ⟨wt.mono hl, ?_⟩
    rcases hl.lt_or_eq with hl|hl
    · exact lower _ (wt.mono (by omega))
    by_cases he : D.word z l = 0
    · rw [he, zero_mul]; exact lower _ .zero
    have hn := D.word_nodup z he
    have hlt : l.Perm (l.toFinset.sort (· ≤ ·)) :=
      (List.perm_ext_iff_of_nodup hn (by simp)).mpr (by simp)
    have hs := single l.toFinset (by rw [← Finset.length_sort (· ≤ ·), ← hlt.length_eq, hl])
    rcases D.word_perm z hlt with h|h
    · rw [h]; exact hs _ hw
    · rw [h, neg_mul, ← mul_neg]; exact hs _ hw.neg

end OAI.NumberTheory.Transcendence.Diff
