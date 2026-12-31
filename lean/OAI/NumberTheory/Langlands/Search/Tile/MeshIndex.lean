module

public import OAI.NumberTheory.Langlands.Search.WindowFacts
public import OAI.NumberTheory.Langlands.Search.Average
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Cast.Field

/-!
# Payload cell mesh

Cells have a column and age per axis. Only the distinguished axis has multiple
columns. Ages run from 0 to 1 in normalized coordinates; columns run from -1 to
1 on axis 0 (so we can scan a moving width-1 band). On any axis there is a short
initial age strip. In each bin we fix a central part outside the initial age,
and on axis 0 inside all the bin's shifted bands.

These indices don't depend on the configuration of physical scales.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Search.Tile
open scoped BigOperators

/-- Resolution; a large enough power also for Gaussian loss estimates. -/
public def M (g n : ℕ) : ℕ :=
  Classical.choose (show ∃ m, m = T g n ^ 40 from ⟨_, rfl⟩)

@[expose] public section

variable (g n : ℕ)

lemma M_eq : M g n = T g n ^ 40 :=
  Classical.choose_spec (show ∃ m, m = T g n ^ 40 from ⟨_, rfl⟩)

lemma M_pos : 0 < M g n := by rw [M_eq]; exact pow_pos (T_pos ..) _

lemma M_pos' : 0 < (M g n : ℝ) := Nat.cast_pos.mpr (M_pos ..)

instance : NeZero (M g n) := ⟨(M_pos ..).ne'⟩

lemma pitchDen_dvd : pitchDen g n ∣ M g n :=
  calc
    _ ∣ T g n * T g n ^ 2 :=
      mul_dvd_mul (B_pow_dvd_T _ _ (by decide)) (dvd_refl _)
    _ = T g n ^ 3 := (pow_succ' ..).symm
    _ ∣ M g n := by rw [M_eq]; exact pow_dvd_pow _ (by decide)

def colspan (a : Ax g) : ℕ := if a.val = 0 then M g n else 1

def cols (a : Ax g) : ℕ := if a.val = 0 then 2 * M g n else 1

abbrev Col (a : Ax g) := Fin (cols g n a)

abbrev Age := Fin (M g n)

abbrev Square (a : Ax g) := Col g n a × Age g n

abbrev Cell := ∀ a, Square g n a

@[simp] lemma colspan_zero : colspan g n 0 = M g n := rfl
@[simp] lemma colspan_succ (i : Fin g) : colspan g n i.succ = 1 := rfl
@[simp] lemma cols_zero : cols g n 0 = 2 * M g n := rfl
@[simp] lemma cols_succ (i : Fin g) : cols g n i.succ = 1 := rfl

lemma colspan_pos (a) : 0 < colspan g n a := by
  unfold colspan
  have := M_pos g n
  split <;> positivity

lemma cols_pos (a) : 0 < cols g n a := by
  unfold cols
  have := M_pos g n
  split <;> positivity

instance (a) : NeZero (cols g n a) := ⟨(cols_pos ..).ne'⟩

instance (i : Fin g) : Subsingleton (Col g n i.succ) :=
  inferInstanceAs (Subsingleton (Fin 1))

def spread {g : ℕ} (a : Ax g) : ℝ := if a.val = 0 then 2 else 1

@[simp] lemma spread_zero : spread (0 : Ax g) = 2 := rfl
@[simp] lemma spread_succ (i : Fin g) : spread i.succ = 1 := rfl

lemma cols_cast (a) : (cols g n a : ℝ) = spread a * colspan g n a := by
  cases a using Fin.cases <;> simp

lemma prod_spread : ∏ a : Ax g, spread a = 2 := by
  simp [Fin.prod_univ_succ]

/-- Number of cells per coarse unit. -/
def chunk := M g n / B n

lemma B_dvd : B n ∣ M g n := (B_dvd_pitchDen ..).trans (pitchDen_dvd ..)

lemma chunk_mul : chunk g n * B n = M g n := Nat.div_mul_cancel (B_dvd ..)

lemma chunk_le : chunk g n ≤ M g n := Nat.div_le_self ..

lemma chunk_cast : (chunk g n : ℝ) = M g n / (B n : ℝ) :=
  Nat.cast_div (B_dvd ..) (B_pos' _).ne'

lemma chunk_ratio : (chunk g n : ℝ) / M g n = 1 / B n := by
  rw [chunk_cast, div_right_comm, div_self (M_pos' ..).ne']

variable {g n}

/-- Initial age strip. -/
def Initial (y : Age g n) : Prop := y.val < chunk g n

def coreLeft (a : Ax g) (b : Bin n) : ℕ :=
  if a.val = 0 then (b.val + 2) * chunk g n else 0

def coreRight (a : Ax g) (b : Bin n) : ℕ :=
  if a.val = 0 then (b.val + 1) * chunk g n + M g n else 1

def core (a : Ax g) (b : Bin n) : Finset (Col g n a) :=
  strip _ (coreLeft a b) (coreRight a b)

/-- The central subrectangle at one axis in bin `b`. -/
def Central {a : Ax g} (b : Bin n) (u : Square g n a) : Prop :=
  ¬ Initial u.2 ∧ u.1 ∈ core a b

def Center (b : Bin n) (x : Cell g n) : Prop := ∀ a, Central b (x a)

def swathCols (s : Win g n) : Finset (Col g n 0) := band (M g n) s

lemma swath_card (s : Win g n) : (swathCols s).card = M g n :=
  band_card (pitchDen_dvd ..) s

lemma swath_overlap (s t : Win g n) :
    ((swathCols s ∩ swathCols t).card : ℝ) = overlap g n s t * M g n :=
  band_overlap (pitchDen_dvd ..) s t

/-- Column in the shifted scan band. -/
def Swath (s : Win g n) (x : Cell g n) : Prop :=
  (x 0).1 ∈ swathCols s

lemma avg_initial (g n : ℕ) :
    (𝔼 y : Age g n, mask (Initial y)) = 1 / B n := by
  simpa [Initial, strip_card (chunk_le g n), chunk_ratio] using
    avg_mask (strip (M g n) 0 (chunk g n))

lemma core_ok (a : Ax g) (b : Bin n) :
    coreLeft a b ≤ coreRight a b ∧ coreRight a b ≤ cols g n a := by
  unfold coreLeft coreRight cols
  split
  · constructor
    · rw [show b.val + 2 = b.val + 1 + 1 by rfl, add_mul (_ + 1), one_mul]
      exact Nat.add_le_add_left (chunk_le ..) _
    · rw [two_mul]
      refine Nat.add_le_add_right ?_ _
      rw [mul_comm]
      exact (Nat.mul_le_mul_left _ (by omega : b.val + 1 ≤ B n)).trans_eq (chunk_mul ..)
  · simp

lemma core_zero_card (g : ℕ) (b : Bin n) :
    (core (0 : Ax g) b).card = M g n - chunk g n := by
  rw [core, strip_card (core_ok _ _).2, coreRight, coreLeft,
    ite_eq_left (by rfl), ite_eq_left (by rfl)]
  rw [show b.val + 2 = b.val + 1 + 1 by rfl, add_mul (_ + 1), one_mul]
  omega

lemma mem_core_succ (b : Bin n) (i : Fin g) (j : Col g n i.succ) :
    j ∈ core i.succ b :=
  mem_strip.mpr ⟨j.val.zero_le, j.isLt⟩

lemma central_succ (b : Bin n) (i : Fin g) (u : Square g n i.succ) :
    Central b u ↔ ¬ Initial u.2 :=
  and_iff_left (mem_core_succ ..)

lemma core_left_cast (g : ℕ) (b : Bin n) :
    (coreLeft (0 : Ax g) b : ℝ) = (binStart b + 1 / B n) * M g n := by
  rw [coreLeft, ite_eq_left (by rfl), Nat.cast_mul, chunk_cast, binStart]
  push_cast
  ring

lemma core_right_cast (g : ℕ) (b : Bin n) :
    (coreRight (0 : Ax g) b : ℝ) = binStart b * M g n + M g n := by
  rw [coreRight, ite_eq_left (by rfl), Nat.cast_add, Nat.cast_mul, chunk_cast, binStart]
  push_cast
  ring

lemma core_subset (s : Win g n) :
    core (0 : Ax g) s.1 ⊆ swathCols s := by
  intro c hc
  obtain ⟨hl, hr⟩ := mem_strip.mp hc
  refine mem_strip.mpr ⟨le_trans ?_ hl, hr.trans_le ?_⟩
  · rw [← Nat.cast_le (α := ℝ), start_cast (pitchDen_dvd ..), core_left_cast]
    refine mul_le_mul_of_nonneg_right ?_ (M_pos' ..).le
    exact (le_add_of_nonneg_right (pitch_pos ..).le).trans (offset_pitch_le_bin s)
  · rw [← Nat.cast_le (α := ℝ), core_right_cast, Nat.cast_add,
      start_cast (pitchDen_dvd ..)]
    exact add_le_add (mul_le_mul_of_nonneg_right (binStart_le_offset s) (M_pos' ..).le) le_rfl

lemma Center.swath {s : Win g n} {x : Cell g n} (hc : Center s.1 x) :
    Swath s x := core_subset s (hc 0).2

lemma avg_lost (s : Win g n) :
    (𝔼 x, mask (Swath s x ∧ ¬Center s.1 x)) ≤ (g + 2 : ℝ) / B n := by
  let bad : Finset (Col g n 0) := swathCols s \ core (0 : Ax g) s.1
  have card : bad.card = chunk g n := by
    rw [show bad.card = _ from Finset.card_sdiff_of_subset (core_subset s),
      swath_card, core_zero_card,
      Nat.sub_sub_self (chunk_le ..)]
  have cbad : (𝔼 x : Cell g n, mask ((x 0).1 ∈ bad)) ≤ 1 / B n := by
    rw [avg_eval (X := Square g n) 0 (fun z => mask (z.1 ∈ bad)), avg_prod]
    simp only [Fintype.expect_const]
    rw [avg_mask, card, Fintype.card_fin, cols_zero, ← chunk_ratio g n]
    exact div_le_div_of_nonneg_left (by positivity) (M_pos' ..)
      (Nat.cast_le.mpr (by omega))
  let early (a : Ax g) (x : Cell g n) := Initial (x a).2
  have avg (a) : (𝔼 x, mask (early a x)) = 1 / B n := by
    unfold early
    rw [avg_eval (X := Square g n) a (fun z => mask (Initial z.2)), avg_prod]
    simp only [avg_initial, Fintype.expect_const]
  have imp (x) (hs : Swath s x ∧ ¬Center s.1 x) :
      (x 0).1 ∈ bad ∨ ∃ a, early a x := by
    by_contra! e
    apply hs.2
    intro a
    refine ⟨e.2 a, ?_⟩
    cases a using Fin.cases
    · exact of_not_not fun hn => e.1 (Finset.mem_sdiff.mpr ⟨hs.1, hn⟩)
    · exact mem_core_succ ..
  calc
    _ ≤ 𝔼 x : Cell g n, (mask ((x 0).1 ∈ bad) + ∑ a, mask (early a x)) :=
      avg_mono fun x => (mask_mono (imp x)).trans ((mask_or_le ..).trans
        (add_le_add le_rfl (mask_exists_le _)))
    _ ≤ 1 / B n + (g + 1 : ℝ) * (1 / B n) := by
      rw [Finset.expect_add_distrib, Finset.expect_sum_comm]
      apply add_le_add cbad
      simp [avg]
    _ = _ := by ring

end
end OAI.NumberTheory.Langlands.Search.Tile
