module

public import OAI.NumberTheory.Langlands.BZ.Segment

/-!
# Reading cuspidal support by a finite difference

In Paper 6 pu:main we compare gamma divisors directly. At a finite place, pairing
with a supercuspidal probe measures a discrete derivative of raw cuspidal support
on that supercuspidal line. For support coming from centered blocks, this is the
signed distribution of endpoints (more precisely, one endpoint of each string
and one past the other endpoint).

Our variable is `s`, the argument of the local factor on the real axis.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Detection

open BZ
open scoped Classical

variable {K : Type} [NontriviallyNormedField K]

/-- Raw count at `s`. -/
def raw (m : Multiset (Letter K)) (σ : UPCusp K) (s : ℝ) : ℤ :=
  m.count ⟨σ, -s⟩

/-- The measured discrete derivative. -/
def gap (m : Multiset (Letter K)) (σ : UPCusp K) (s : ℝ) : ℤ :=
  raw m σ s - raw m σ (s - 1)

/-- Leftmost endpoint (as a function of height). -/
def tip (h : ℕ) : ℝ := -(h : ℝ) / 2

/-- Read off a height profile at `s`. -/
def sample (c : ℕ → ℤ) (s : ℝ) : ℤ :=
  if h : ∃ k, tip k = s then c h.choose else 0

lemma tip_injective : Function.Injective tip := by
  intro a b h
  have : -(a : ℝ) = -b := div_left_inj' (two_ne_zero' ℝ) |>.mp h
  exact Nat.cast_injective (neg_inj.mp this)

lemma sample_tip (c : ℕ → ℤ) (k : ℕ) : sample c (tip k) = c k := by
  have h : ∃ i, tip i = tip k := ⟨_, rfl⟩
  rw [sample, dite_eq_left h, tip_injective h.choose_spec]

lemma raw_eq [DecidableEq (Letter K)] (m : Multiset (Letter K)) (σ : UPCusp K) (s : ℝ) :
    raw m σ s = m.count ⟨σ, -s⟩ := by
  unfold raw
  congr

lemma gap_add (m n : Multiset (Letter K)) (σ : UPCusp K) (s : ℝ) :
    gap (m + n) σ s = gap m σ s + gap n σ s := by
  simp only [gap, raw, Multiset.count_add, Nat.cast_add]
  exact add_sub_add_comm ..

lemma raw_vanish (m : Multiset (Letter K)) (σ : UPCusp K) :
    ∃ d : ℝ, ∀ s < d, raw m σ s = 0 := by
  obtain ⟨b, hb⟩ := ((m.map Letter.exp).toFinset.finite_toSet).bddAbove
  refine ⟨-b, fun s hs ↦ ?_⟩
  have : (⟨σ, -s⟩ : Letter K) ∉ m := by
    intro h
    exact (show b < -s by simpa only [neg_neg] using neg_lt_neg hs).not_ge (hb (Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr
      ⟨_, h, rfl⟩)))
  rw [raw, Multiset.count_eq_zero.mpr this, Nat.cast_zero]

lemma raw_eq_of_gap {m n : Multiset (Letter K)} {σ}
    (e : ∀ s, gap m σ s = gap n σ s) (s : ℝ) :
    raw m σ s = raw n σ s := by
  obtain ⟨b, hb⟩ := raw_vanish m σ
  obtain ⟨c, hc⟩ := raw_vanish n σ
  obtain ⟨k, hk⟩ := exists_nat_gt (s - min b c)
  induction k generalizing s with
  | zero =>
    rw [Nat.cast_zero, sub_neg, lt_min_iff] at hk
    rw [hb s hk.1, hc s hk.2]
  | succ k ih =>
    rw [Nat.cast_succ, ← sub_lt_iff_lt_add, sub_right_comm] at hk
    have hs := e s
    rw [gap, gap, ih _ hk] at hs
    exact sub_left_inj.mp hs

lemma gap_ext {m n : Multiset (Letter K)} (P : UPCusp K → Prop)
    (hm : ∀ l ∈ m, P l.base) (hn : ∀ l ∈ n, P l.base)
    (e : ∀ σ, P σ → ∀ s, gap m σ s = gap n σ s) :
    m = n := by
  refine Multiset.ext.mpr ?_
  rintro ⟨σ, x⟩
  by_cases h : P σ
  · have e' := raw_eq_of_gap (e σ h) (-x)
    rw [raw_eq, raw_eq, neg_neg] at e'
    exact Nat.cast_injective e'
  · rw [Multiset.count_eq_zero.mpr (fun h' ↦ h (hm _ h')),
      Multiset.count_eq_zero.mpr (fun h' ↦ h (hn _ h'))]

/-- The centered segment. -/
def string (σ : UPCusp K) (h : ℕ) : Seg K := ⟨⟨σ, 0⟩, h⟩

lemma raw_string_letter (τ : UPCusp K) (h k : ℕ) (σ : UPCusp K) (s : ℝ) :
    raw {(string τ h).letter k} σ s = if σ = τ ∧ s = tip h + k then 1 else 0 := by
  have e : (string τ h).letter k = ⟨τ, -(tip h + k)⟩ := by
    have : (0 : ℝ) + (h / 2 - k) = -(tip h + k) := by
      rw [tip, neg_div, neg_add', neg_neg, zero_add]
    exact congrArg (Letter.mk τ) this
  rw [raw, Multiset.count_singleton, e]
  simp only [Letter.mk.injEq, neg_inj, apply_ite ((↑) : ℕ → ℤ), Nat.cast_one, Nat.cast_zero]

lemma gap_string_range (τ : UPCusp K) (h k : ℕ) (σ : UPCusp K) (s : ℝ) :
    gap ((List.range k).map (string τ h).letter) σ s =
      (if σ = τ ∧ s = tip h then 1 else 0) - (if σ = τ ∧ s = tip h + k then 1 else 0) := by
  induction k with
  | zero => simp [gap, raw]
  | succ k ih =>
    rw [List.range_succ, List.map_append, ← Multiset.coe_add, gap_add, ih]
    change _ + gap {(string τ h).letter k} σ s = _
    simp only [gap, raw_string_letter, sub_eq_iff_eq_add, Nat.cast_succ, ← add_assoc]
    exact sub_add_sub_cancel ..

lemma gap_string (τ : UPCusp K) (h : ℕ) (σ : UPCusp K) (s : ℝ) :
    gap (string τ h).letters σ s =
      (if σ = τ ∧ s = tip h then 1 else 0) - (if σ = τ ∧ 1 - s = tip h then 1 else 0) := by
  have e : tip h + (↑h + 1) = 1 - tip h := by
    rw [tip, neg_div]
    rw [← add_assoc, neg_add_eq_sub, sub_neg_eq_add, sub_half, add_comm]
  have es : s = 1 - tip h ↔ 1 - s = tip h := by
    rw [eq_sub_iff_add_eq, sub_eq_iff_eq_add', eq_comm]
  simp only [Seg.letters, show (string τ h).ht = h from rfl, gap_string_range, Nat.cast_succ, e, es]

variable (m : Multiset (UPCusp K × ℕ))

/-- The cuspidal support of a list of centered segments. -/
def spread : Multiset (Letter K) :=
  expand (m.map fun a ↦ string a.1 a.2)

/-- The positive (leftmost) boundary before taking the derivative. -/
def start (σ : UPCusp K) : ℝ → ℤ :=
  sample (fun h ↦ m.count (σ, h))

lemma start_eq [DecidableEq (UPCusp K × ℕ)] (σ : UPCusp K) :
    start m σ = sample (fun h ↦ m.count (σ, h)) := by
  unfold start
  congr
  funext h
  congr

lemma start_cons (τ : UPCusp K) (k : ℕ) (σ : UPCusp K) (s : ℝ) :
    start ((τ, k) ::ₘ m) σ s = start m σ s + (if σ = τ ∧ s = tip k then 1 else 0) := by
  by_cases h : ∃ i, tip i = s
  · obtain ⟨i, rfl⟩ := h
    rw [start, sample_tip, start, sample_tip, Multiset.count_cons]
    simp [tip_injective.eq_iff]
  · have hs : ¬(σ = τ ∧ s = tip k) := fun hs ↦ h ⟨_, hs.2.symm⟩
    rw [start, sample, dite_eq_right h, start, sample, dite_eq_right h, ite_eq_right hs, add_zero]

lemma start_zero (σ : UPCusp K) (s : ℝ) : start 0 σ s = 0 := by
  unfold start sample
  split
  · simp only [Multiset.count_zero, Nat.cast_zero]
  · rfl

/-- For centered strings, the derivative is read off from block multiplicities. -/
theorem gap_spread (σ : UPCusp K) (s : ℝ) :
    gap (spread m) σ s = start m σ s - start m σ (1 - s) := by
  induction m using Multiset.induction with
  | empty => simp [gap, raw, spread, expand, start_zero]
  | @cons a m ih =>
    obtain ⟨τ, k⟩ := a
    rw [start_cons, start_cons, add_sub_add_comm, ← ih, ← gap_string τ k, ← gap_add]
    rw [spread, Multiset.map_cons, expand, Multiset.cons_bind, add_comm]
    rfl

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Detection
